# The Shadow Line: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`shadow-line`](https://github.com/johnzfitch/shadow-line). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Notation and the libraries used

The operator `L_k` (`recencyOp`, `RecencyDom`) and its eigenvalues are from the library `RecencyOperator`, the Robin
conditions from `ShadowTokens`, the forms of real weight, the harmonic Maass forms and the operator `ξ_k` from
`ContextShadow`, the algebra `H₃(𝕆)` (`J`), its cubic norm (`nrm`), the group `F4` and the Lie algebra `DerJ` from
`AlbertPairChannels`, and the group `Str` of the linear maps that preserve the norm and its Lie algebra `redStr` from
`TripleCoincidence`.

`ℂHⁿ(-4)` is the space of the lines of the vectors `z ∈ ℂ^{1,n}` with `⟨z,z⟩ = -1`. The distance is given by
`cosh d(z,w) = |⟨z,w⟩|`, and the metric is the real part of the form on the horizontal parts of the tangent vectors.

```lean
-- HyperbolicModel.lean
def form (z w : Fin (n + 1) → ℂ) : ℂ :=
  -(conj (z 0) * w 0) + ∑ i : Fin n, conj (z i.succ) * w i.succ

noncomputable def hdist (z w : Fin (n + 1) → ℂ) : ℝ := Real.arcosh ‖form z w‖

lemma cosh_hdist {z w : Fin (n + 1) → ℂ} (hz : form z z = -1) (hw : form w w = -1) :
    Real.cosh (hdist z w) = ‖form z w‖

lemma hdist_smul {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (z w : Fin (n + 1) → ℂ) :
    hdist (a • z) (b • w) = hdist z w
```

```lean
-- SiegelModel.lean
noncomputable def hor (z w : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ := w + form z w • z

noncomputable def cmet (z w w' : Fin (n + 1) → ℂ) : ℝ := (form (hor z w) (hor z w')).re
```

## Definition 1.1, equations (1) and (2)

`L_k = -y^{2-k} ∂_y (y^k ∂_y)`. The Liouville transform `u(t) = e^{αt} f(e^t)`, `α = (k-1)/2`, conjugates it to
`H_α = -∂_t² + α²`. Up to a constant factor, `|Γ(k/2+iξ)|²/Γ(k)` is the dilation spectral density of the
lowest-weight vector `y^{k/2} e^{-y}`, the squared modulus of the Mellin transform.

```lean
-- SlabSpectrum.lean
theorem liouville_transform {k : ℝ} {f f' : ℝ → ℝ} {t : ℝ}
    (hf : ∀ᶠ y in 𝓝 (Real.exp t), HasDerivAt f (f' y) y)
    (hf' : DifferentiableAt ℝ f' (Real.exp t)) :
    Real.exp ((k - 1) / 2 * t) * recencyOp k f' (Real.exp t) =
      -deriv (deriv fun t => Real.exp ((k - 1) / 2 * t) * f (Real.exp t)) t +
        ((k - 1) / 2) ^ 2 * (Real.exp ((k - 1) / 2 * t) * f (Real.exp t))

theorem mellin_lowest_weight {k : ℝ} (hk : 0 < k) (ξ : ℝ) :
    ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ ((k / 2 : ℂ) + Complex.I * ξ) * Complex.exp (-y) / y =
      Complex.Gamma (k / 2 + Complex.I * ξ)
```

## Definition 1.2, horospherical coordinates

In the coordinates `t = log y`, `ζ ∈ ℂ^{n-1}`, `v ∈ ℝ` of `ℂHⁿ`, `n = m + 2`, the horospheres centred at `p_∞` are the sets
`t = const`, and the metric is `dt² + e^{-2t}|dζ|² + e^{-4t}(dv - Im⟨ζ,dζ⟩)²`.

```lean
-- SiegelModel.lean
theorem geodesic {z₀ u : Fin (n + 1) → ℂ} (h0 : form z₀ z₀ = -1) (hu : form u u = 1)
    (h0u : form z₀ u = 0) :
    let c := fun t : ℝ => (Real.cosh t : ℂ) • z₀ + (Real.sinh t : ℂ) • u
    (∀ t, ∃ c', HasDerivAt c c' t ∧ cmet (c t) c' c' = 1) ∧ ∀ s t, hdist (c s) (c t) = |s - t|

def hip (a b : Fin (m + 1) → ℂ) : ℂ := ∑ j, conj (a j) * b j

noncomputable def nsq (a : Fin (m + 1) → ℂ) : ℝ := ∑ j, ‖a j‖ ^ 2

noncomputable def siegel (U : ℂ) (Z : Fin (m + 1) → ℂ) (W : ℂ) : Fin (m + 2 + 1) → ℂ :=
  Fin.cons ((U + W) / √2) (Fin.cons ((U - W) / √2) Z)

noncomputable def ucoord (t : ℝ) (ζ : Fin (m + 1) → ℂ) (v : ℝ) : ℂ :=
  (((nsq ζ + Real.exp t ^ 2) / 2 : ℝ) : ℂ) + v * I

noncomputable def lift (t : ℝ) (ζ : Fin (m + 1) → ℂ) (v : ℝ) : Fin (m + 2 + 1) → ℂ :=
  (Real.exp (-t) : ℂ) • siegel (ucoord t ζ v) ζ 1

noncomputable def pInf : Fin (m + 2 + 1) → ℂ := siegel 1 0 0

theorem mem_horosphere_iff (t : ℝ) (ζ : Fin (m + 1) → ℂ) (v h : ℝ) :
    lift t ζ v ∈ horosphere pInf h ↔ t = Real.log 2 - h

theorem exists_coords {z : Fin (m + 2 + 1) → ℂ} (hz : form z z = -1) :
    ∃ (c : ℂ) (t : ℝ) (ζ : Fin (m + 1) → ℂ) (v : ℝ), ‖c‖ = 1 ∧ z = c • lift t ζ v

theorem coords_unique {c c' : ℂ} (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1) {t t' v v' : ℝ}
    {ζ ζ' : Fin (m + 1) → ℂ} (h : c • lift t ζ v = c' • lift t' ζ' v') :
    t = t' ∧ ζ = ζ' ∧ v = v'

theorem cmet_lift {t v : ℝ → ℝ} {ζ : ℝ → Fin (m + 1) → ℂ} {t' v' : ℝ} {ζ' : Fin (m + 1) → ℂ}
    {s : ℝ} (ht : HasDerivAt t t' s) (hζ : HasDerivAt ζ ζ' s) (hv : HasDerivAt v v' s) :
    ∃ L, HasDerivAt (fun s => lift (t s) (ζ s) (v s)) L s ∧
      cmet (lift (t s) (ζ s) (v s)) L L = t' ^ 2 + Real.exp (-t s) ^ 2 * nsq ζ' +
        Real.exp (-t s) ^ 4 * (v' - (hip (ζ s) ζ').im) ^ 2
```

```lean
-- SlabSpectrum.lean
noncomputable def height (z : Fin (m + 2 + 1) → ℂ) : ℝ := ‖form pInf z‖⁻¹

lemma height_lift {c : ℂ} (hc : ‖c‖ = 1) (t : ℝ) (ζ : Fin (m + 1) → ℂ) (v : ℝ) :
    height (c • lift t ζ v) = Real.exp t

theorem horosphere_dist (s t : ℝ) : IsLeast {d | ∃ z w : Fin (m + 2 + 1) → ℂ, form z z = -1 ∧
    form w w = -1 ∧ height z = Real.exp s ∧ height w = Real.exp t ∧ d = hdist z w} |s - t|
```

## Definition 1.2, the solvable group `AN`

In the Iwasawa decomposition of `SU(1,n)` the solvable part `AN` acts simply transitively on `ℂHⁿ`.

```lean
-- SolvableGroup.lean
@[ext] structure AN (m : ℕ) where
  /-- the logarithm of the dilation -/
  τ : ℝ
  /-- the part of the translation in `ℂ^{n-1}` -/
  β : Fin (m + 1) → ℂ
  /-- the part of the translation in the centre -/
  b : ℝ

noncomputable def AN.act (g : AN m) (z : Fin (m + 2 + 1) → ℂ) : Fin (m + 2 + 1) → ℂ :=
  an g.τ g.β g.b z

theorem an_linear (τ : ℝ) (β : Fin (m + 1) → ℂ) (b : ℝ) (c c' : ℂ) (z w : Fin (m + 2 + 1) → ℂ) :
    an τ β b (c • z + c' • w) = c • an τ β b z + c' • an τ β b w

theorem an_mul (g h : AN m) (z : Fin (m + 2 + 1) → ℂ) : (g * h).act z = g.act (h.act z)

theorem AN.act_form (g : AN m) (z w : Fin (m + 2 + 1) → ℂ) :
    form (g.act z) (g.act w) = form z w

theorem an_simply_transitive {z w : Fin (m + 2 + 1) → ℂ} (hz : form z z = -1)
    (hw : form w w = -1) : ∃! g : AN m, ∃ c : ℂ, ‖c‖ = 1 ∧ w = c • g.act z
```

## Definition 1.2, the hypersurfaces `HR` and `M_r`

`M_r` is an orbit of a connected closed subgroup of codimension one of `AN`. It is the equidistant hypersurface at the distance `r` from
`HR = M_0` (Lemma 3.1 (2)).

```lean
-- Equidistant.lean
def Mr (m : ℕ) (r : ℝ) : Set (Fin (m + 2 + 1) → ℂ) :=
  {z | ∃ (c : ℂ) (t : ℝ) (ζ : Fin (m + 1) → ℂ) (v : ℝ), ‖c‖ = 1 ∧ z = c • lift t ζ v ∧
    (ζ 0).re = Real.exp t * Real.sinh r}

theorem existsUnique_Mr {z : Fin (m + 2 + 1) → ℂ} (hz : form z z = -1) : ∃! r, z ∈ Mr m r

theorem Mr_dist {r : ℝ} {z : Fin (m + 2 + 1) → ℂ} (hz : z ∈ Mr m r) :
    IsLeast {d | ∃ w ∈ Mr m 0, d = hdist z w} |r|

theorem dist_Mr {r : ℝ} {z : Fin (m + 2 + 1) → ℂ} (hz : form z z = -1) :
    IsLeast {d | ∃ w ∈ Mr m 0, d = hdist z w} |r| ↔ z ∈ Mr m r ∨ z ∈ Mr m (-r)

noncomputable def an (τ : ℝ) (β : Fin (m + 1) → ℂ) (b : ℝ) (z : Fin (m + 2 + 1) → ℂ) :
    Fin (m + 2 + 1) → ℂ :=
  let U := (z 0 + z 1) / √2
  let W := (z 0 - z 1) / √2
  let Z : Fin (m + 1) → ℂ := fun j => z j.succ.succ
  siegel (Real.exp τ * U + hip β Z + ((nsq β / 2 : ℝ) + b * I) * (Real.exp (-τ) * W))
    (Z + (Real.exp (-τ) * W : ℂ) • β) (Real.exp (-τ) * W)

theorem an_form (τ : ℝ) (β : Fin (m + 1) → ℂ) (b : ℝ) (z w : Fin (m + 2 + 1) → ℂ) :
    form (an τ β b z) (an τ β b w) = form z w

theorem an_lift (τ t v b : ℝ) (β ζ : Fin (m + 1) → ℂ) :
    an τ β b (lift t ζ v) = lift (t + τ) ((Real.exp τ : ℂ) • ζ + β)
      (Real.exp τ ^ 2 * v + b + (hip β ((Real.exp τ : ℂ) • ζ)).im)

theorem an_comp (τ τ' b b' t v : ℝ) (β β' ζ : Fin (m + 1) → ℂ) :
    an τ β b (an τ' β' b' (lift t ζ v)) = an (τ + τ') ((Real.exp τ : ℂ) • β' + β)
      (Real.exp τ ^ 2 * b' + b + (hip β ((Real.exp τ : ℂ) • β')).im) (lift t ζ v)

theorem Mr_eq_orbit (r : ℝ) : Mr m r = {z | ∃ (c : ℂ) (τ : ℝ) (β : Fin (m + 1) → ℂ) (b : ℝ),
    ‖c‖ = 1 ∧ (β 0).re = 0 ∧
      z = c • an τ β b (lift 0 (Pi.single 0 ((Real.sinh r : ℝ) : ℂ)) 0)}
```

```lean
-- SolvableGroup.lean
def codimOne (m : ℕ) : Subgroup (AN m) where
  carrier := {g | (g.β 0).re = 0}
  one_mem' := rfl
  mul_mem' {g h} hg hh := by
    change ((Real.exp g.τ : ℂ) * h.β 0 + g.β 0).re = 0
    rw [add_re, re_ofReal_mul, show (h.β 0).re = 0 from hh, show (g.β 0).re = 0 from hg]; ring
  inv_mem' {g} hg := by
    change ((-Real.exp (-g.τ) : ℂ) * g.β 0).re = 0
    rw [← ofReal_neg, re_ofReal_mul, show (g.β 0).re = 0 from hg, mul_zero]

theorem isClosed_subgroups :
    IsClosed (heis m : Set (AN m)) ∧ IsClosed (codimOne m : Set (AN m))

theorem Mr_orbit {r : ℝ} {z : Fin (m + 2 + 1) → ℂ} (hz : z ∈ Mr m r) (w : Fin (m + 2 + 1) → ℂ) :
    w ∈ Mr m r ↔ ∃ g ∈ codimOne m, ∃ c : ℂ, ‖c‖ = 1 ∧ w = c • g.act z
```

## Proposition 1.1, the induced metric

The metric that `ℂHⁿ(-4)` induces on `M_r`, in `2n - 1` coordinates. The volume density of `M_r` is
`cosh r · e^{-(2n-1)t}`, and `|∇t|² = sech² r`.

```lean
-- InducedMetric.lean
noncomputable def pullMetric (F : (ι → ℝ) → Fin (n + 1) → ℂ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  of fun i j => cmet (F x) (fderiv ℝ F x (Pi.single i 1)) (fderiv ℝ F x (Pi.single j 1))

abbrev Idx (m : ℕ) := Option (Option (Option (Fin m × Fin 2)))

lemma card_Idx (m : ℕ) : Fintype.card (Idx m) = 2 * (m + 2) - 1

noncomputable def zeta (r : ℝ) (x : Idx m → ℝ) : Fin (m + 1) → ℂ :=
  Fin.cons (((Real.exp (x none) * Real.sinh r : ℝ) : ℂ) + x (some (some none)) * I)
    fun j => (x (some (some (some (j, 0)))) : ℂ) + x (some (some (some (j, 1)))) * I

noncomputable def param (r : ℝ) (x : Idx m → ℝ) : Fin (m + 2 + 1) → ℂ :=
  lift (x none) (zeta r x) (x (some none))

lemma param_mem (r : ℝ) (x : Idx m → ℝ) : param r x ∈ Mr m r

theorem exists_param {r : ℝ} {z : Fin (m + 2 + 1) → ℂ} (hz : z ∈ Mr m r) :
    ∃! x : Idx m → ℝ, ∃ c : ℂ, ‖c‖ = 1 ∧ z = c • param r x

noncomputable def omg (r : ℝ) (x : Idx m → ℝ) : Idx m → ℝ
  | none => -(x (some (some none)) * (Real.exp (x none) * Real.sinh r))
  | some none => 0
  | some (some none) => Real.exp (x none) * Real.sinh r
  | some (some (some (j, k))) =>
    if k = 0 then -x (some (some (some (j, 1)))) else x (some (some (some (j, 0))))

noncomputable def dgl (r : ℝ) (x : Idx m → ℝ) : Idx m → ℝ
  | none => Real.cosh r ^ 2
  | some none => Real.exp (-x none) ^ 4
  | some (some _) => Real.exp (-x none) ^ 2

noncomputable def shr (r : ℝ) (x : Idx m → ℝ) : Matrix (Idx m) (Idx m) ℝ :=
  1 - vecMulVec (Pi.single (some none) 1) (omg r x)

noncomputable def metric (r : ℝ) (x : Idx m → ℝ) : Matrix (Idx m) (Idx m) ℝ :=
  (shr r x)ᵀ * diagonal (dgl r x) * shr r x

lemma metric_quad (r : ℝ) (x ξ : Idx m → ℝ) : ξ ⬝ᵥ metric r x *ᵥ ξ =
    Real.cosh r ^ 2 * ξ none ^ 2 +
      Real.exp (-x none) ^ 4 * (ξ (some none) - omg r x ⬝ᵥ ξ) ^ 2 +
      Real.exp (-x none) ^ 2 * (ξ (some (some none)) ^ 2 +
        ∑ j : Fin m, (ξ (some (some (some (j, 0)))) ^ 2 + ξ (some (some (some (j, 1)))) ^ 2))

theorem pullMetric_param (r : ℝ) (x : Idx m → ℝ) : pullMetric (param r) x = metric r x

theorem det_metric (r : ℝ) (x : Idx m → ℝ) :
    (metric r x).det = (Real.cosh r * Real.exp (-x none) ^ (2 * (m + 2) - 1)) ^ 2

theorem inv_metric (r : ℝ) (x : Idx m → ℝ) (i : Idx m) : (metric r x)⁻¹ i none =
    (Real.cosh r ^ 2)⁻¹ * ((if i = none then 1 else 0) +
      if i = some none then omg r x none else 0)
```

```lean
-- HeightOperator.lean
theorem norm_grad_height (r : ℝ) (x : Idx m → ℝ) :
    gradInner (pullMetric (param r)) (fun x => x none) (fun x => x none) x =
      (Real.cosh r ^ 2)⁻¹
```

## Proposition 1.1, the operator on height functions, and Remark 1.1

`Δ_{k,r} f = Δ_{M_r} f + ⟨∇ log w, ∇f⟩`, `w = y^{k+2n-2}`. On functions of `y` alone `Δ_{M_r} f = sech²(r)(f'' - (2n-1) f')` in the
variable `t`, and `-Δ_{k,r} f = sech²(r) L_k f`. For `k = 2 - 2n` no weight is needed.

```lean
-- HeightOperator.lean
noncomputable def pd (i : ι) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ := fderiv ℝ F x (Pi.single i 1)

noncomputable def lap (G : (ι → ℝ) → Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  (√(G x).det)⁻¹ * ∑ i, pd i (fun x => √(G x).det * ∑ j, (G x)⁻¹ i j * pd j F x) x

noncomputable def gradInner (G : (ι → ℝ) → Matrix ι ι ℝ) (F H : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, pd i F x * ∑ j, (G x)⁻¹ i j * pd j H x

noncomputable def wlap (G : (ι → ℝ) → Matrix ι ι ℝ) (w F : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  lap G F x + gradInner G (fun x => Real.log (w x)) F x

theorem lap_height {r : ℝ} {φ φ' : ℝ → ℝ} {φ'' : ℝ} {x : Idx m → ℝ}
    (h : ∀ᶠ t in 𝓝 (x none), HasDerivAt φ (φ' t) t) (h' : HasDerivAt φ' φ'' (x none)) :
    lap (pullMetric (param r)) (fun x => φ (x none)) x =
      (Real.cosh r ^ 2)⁻¹ * (φ'' - (2 * (m + 2) - 1) * φ' (x none))

theorem height_operator (k r : ℝ) {f f' : ℝ → ℝ} {x : Idx m → ℝ}
    (hf : ∀ᶠ y in 𝓝 (Real.exp (x none)), HasDerivAt f (f' y) y)
    (hf' : DifferentiableAt ℝ f' (Real.exp (x none))) :
    -wlap (pullMetric (param r)) (fun x => Real.exp (x none) ^ (k + 2 * (m + 2 : ℕ) - 2))
      (fun x => f (Real.exp (x none))) x =
        (Real.cosh r ^ 2)⁻¹ * recencyOp k f' (Real.exp (x none))

theorem height_operator_unweighted (r : ℝ) {f f' : ℝ → ℝ} {x : Idx m → ℝ}
    (hf : ∀ᶠ y in 𝓝 (Real.exp (x none)), HasDerivAt f (f' y) y)
    (hf' : DifferentiableAt ℝ f' (Real.exp (x none))) :
    -lap (pullMetric (param r)) (fun x => f (Real.exp (x none))) x =
      (Real.cosh r ^ 2)⁻¹ * recencyOp (2 - 2 * (m + 2 : ℕ)) f' (Real.exp (x none))
```

## Proposition 1.1, the eigenvalues on the slab

On height functions on the slab `1 < y < e^L` of `M_r` with Neumann conditions the eigenvalues are `0` and
`sech²(r)((k-1)²/4 + m²π²/L²)`, `m ≥ 1`. As `r → ∞` they tend to `0`.

```lean
-- SlabSpectrum.lean
noncomputable def heightMode (k L : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  y ^ (-shift k) * mode (shift k) L n (Real.log y)

structure IsHeightEigenfunction (m : ℕ) (k r L l : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 f (Ioi 0)
  ne_zero : ∃ y ∈ Icc 1 (Real.exp L), f y ≠ 0
  eigen : ∀ x : Idx m → ℝ, x none ∈ Ioo 0 L →
    -wlap (pullMetric (param r)) (fun x => Real.exp (x none) ^ (k + 2 * (m + 2 : ℕ) - 2))
      (fun x => f (Real.exp (x none))) x = l * f (Real.exp (x none))
  neumann : ∀ x : Idx m → ℝ, x none = 0 ∨ x none = L →
    gradInner (pullMetric (param r)) (fun x => x none) (fun x => f (Real.exp (x none))) x = 0

theorem slab_eigenvalues (m : ℕ) (k r : ℝ) {L : ℝ} (hL : 0 < L) (l : ℝ) :
    (∃ f, IsHeightEigenfunction m k r L l f) ↔ l = 0 ∨ ∃ j : ℕ, 1 ≤ j ∧
      l = (Real.cosh r ^ 2)⁻¹ * ((k - 1) ^ 2 / 4 + j ^ 2 * Real.pi ^ 2 / L ^ 2)

theorem slab_eigenvalues_tendsto (k L : ℝ) (j : ℕ) : Tendsto (fun r : ℝ =>
    (Real.cosh r ^ 2)⁻¹ * ((k - 1) ^ 2 / 4 + j ^ 2 * Real.pi ^ 2 / L ^ 2)) atTop (𝓝 0)
```

## Proposition 1.1, the limit horosphere

On the limit horosphere, which is foliated by horocycles, every height function is constant.

```lean
-- SlabSpectrum.lean
def MrBase (m : ℕ) (r : ℝ) : Set (Fin (m + 2 + 1) → ℂ) :=
  {z | an 0 (Pi.single 0 ((Real.sinh r : ℝ) : ℂ)) 0 z ∈ Mr m r}

lemma lift_mem_MrBase (r t : ℝ) (ζ : Fin (m + 1) → ℂ) (v : ℝ) :
    lift t ζ v ∈ MrBase m r ↔ (ζ 0).re = (Real.exp t - 1) * Real.sinh r

theorem limit_horosphere :
    (∀ (ζ : Fin (m + 1) → ℂ) (v : ℝ), ∃ t : ℝ → ℝ, Tendsto t atTop (𝓝 0) ∧
      ∀ᶠ r in atTop, lift (t r) ζ v ∈ MrBase m r) ∧
    ∀ (r t v : ℕ → ℝ) (ζ : ℕ → Fin (m + 1) → ℂ) (t₀ v₀ : ℝ) (ζ₀ : Fin (m + 1) → ℂ),
      Tendsto r atTop atTop → Tendsto t atTop (𝓝 t₀) → Tendsto ζ atTop (𝓝 ζ₀) →
      Tendsto v atTop (𝓝 v₀) → (∀ j, lift (t j) (ζ j) (v j) ∈ MrBase m (r j)) → t₀ = 0

theorem height_horosphere (f : ℝ → ℝ) {h : ℝ} {z w : Fin (m + 2 + 1) → ℂ}
    (hz : z ∈ horosphere pInf h) (hw : w ∈ horosphere pInf h) :
    f (height z) = f (height w)
```

```lean
-- ReebFlow.lean
noncomputable def centreGen (m : ℕ) : Matrix (Fin (m + 2 + 1)) (Fin (m + 2 + 1)) ℂ :=
  LinearMap.toMatrix'
    { toFun := fun v => (-I * form pInf v) • pInf
      map_add' := fun v w => by rw [form_add_right]; module
      map_smul' := fun c v => by rw [form_smul_right, RingHom.id_apply]; module }

theorem horosphere_foliation (t : ℝ) :
    (∀ (ζ : Fin (m + 1) → ℂ) (v : ℝ), IsHorocycle pInf (fun s : ℝ => lift t ζ (v + s)) ∧
      ∀ s, lift t ζ (v + s) ∈ horosphere pInf (Real.log 2 - t)) ∧
    ∀ z ∈ horosphere (pInf : Fin (m + 2 + 1) → ℂ) (Real.log 2 - t),
      ∃! ζ : Fin (m + 1) → ℂ, ∃ (c : ℂ) (s : ℝ), ‖c‖ = 1 ∧ z = c • lift t ζ s
```

## Proposition 1.1, the Robin condition

In the gauge `u = e^{αt} f(e^t)` the Neumann condition is `u' = βu` with `β = (k-1)/2`. At `k = 3/2` this is `β = 1/4`, which pins
the zero-mode `λ_0 = 0`.

```lean
-- SlabSpectrum.lean
theorem neumann_iff_robin (k r : ℝ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0)) (x : Idx m → ℝ) :
    gradInner (pullMetric (param r)) (fun x => x none) (fun x => f (Real.exp (x none))) x = 0 ↔
      deriv (fun t => Real.exp ((k - 1) * t / 2) * f (Real.exp t)) (x none) =
        (k - 1) / 2 * (Real.exp ((k - 1) * x none / 2) * f (Real.exp (x none)))

theorem zero_mode : ((3 / 2 : ℝ) - 1) / 2 = 1 / 4 ∧
    (∀ t : ℝ, Real.exp ((3 / 2 - 1) * t / 2) * 1 = Real.exp (t / 4)) ∧
    ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (t / 4)) (1 / 4 * Real.exp (t / 4)) t ∧
      -(deriv (deriv fun t : ℝ => Real.exp (t / 4)) t) + (1 / 4) ^ 2 * Real.exp (t / 4) = 0
```

## Definition 2.1, horosphere and horocycle

A horosphere is a level set of a Busemann function. A horocycle is an orbit of a one-parameter group of unipotent isometries that
fixes the ideal point; it lies on a horosphere.

```lean
-- HelixHorocycle.lean
def horosphere (p : Fin (n + 1) → ℂ) (h : ℝ) : Set (Fin (n + 1) → ℂ) :=
  {z | form z z = -1 ∧ Real.log (2 * ‖form p z‖) = h}

theorem busemann_limit {z z₀ u : Fin (n + 1) → ℂ} (hz : form z z = -1) (h0 : form z₀ z₀ = -1)
    (hu : form u u = 1) (h0u : form z₀ u = 0) :
    Tendsto (fun t : ℝ => hdist z ((Real.cosh t : ℂ) • z₀ + (Real.sinh t : ℂ) • u) - t) atTop
      (𝓝 (Real.log (2 * ‖form ((1 / 2 : ℂ) • (z₀ + u)) z‖)))

def IsHorocycle (p : Fin (n + 1) → ℂ) (γ : ℝ → Fin (n + 1) → ℂ) : Prop :=
  (p ≠ 0 ∧ form p p = 0) ∧ ∃ U : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
    (∀ s t, U (s + t) = U s * U t) ∧ Continuous U ∧ (∃ s, U s ≠ 1) ∧
    (∀ s, IsNilpotent (U s - 1)) ∧ (∀ s, (U s).det = 1) ∧
    (∀ s v w, form (U s *ᵥ v) (U s *ᵥ w) = form v w) ∧ (∀ s, U s *ᵥ p = p) ∧
    ∀ s, ∃ c : ℂ, ‖c‖ = 1 ∧ γ s = c • U s *ᵥ γ 0

theorem IsHorocycle.horosphere {p : Fin (n + 1) → ℂ} {γ : ℝ → Fin (n + 1) → ℂ}
    (h : IsHorocycle p γ) (h0 : form (γ 0) (γ 0) = -1) : ∃ b, ∀ s, γ s ∈ horosphere p b

lemma isHorocycle_unip (hN : N ^ 3 = 0) (hN0 : N ≠ 0)
    (hskew : ∀ v w, form (N *ᵥ v) w = -form v (N *ᵥ w)) {p : Fin (n + 1) → ℂ} (hp0 : p ≠ 0)
    (hpp : form p p = 0) (hNp : N *ᵥ p = 0) {γ : ℝ → Fin (n + 1) → ℂ}
    (hγ : ∀ s, ∃ c : ℂ, ‖c‖ = 1 ∧ γ s = c • unip N s *ᵥ γ 0) : IsHorocycle p γ
```

## Definition 2.1, the Heisenberg group

Each horosphere carries the structure of a Heisenberg group `H_{n-1}`.

```lean
-- SolvableGroup.lean
def heis (m : ℕ) : Subgroup (AN m) where
  carrier := {g | g.τ = 0}
  one_mem' := rfl
  mul_mem' hg hh := (congrArg₂ (· + ·) hg hh).trans (add_zero 0)
  inv_mem' hg := (congrArg Neg.neg hg).trans neg_zero

theorem heis_mul (β β' : Fin (m + 1) → ℂ) (b b' : ℝ) :
    (⟨0, β, b⟩ * ⟨0, β', b'⟩ : AN m) = ⟨0, β + β', b + b' + (hip β β').im⟩

theorem heis_commutator (β β' : Fin (m + 1) → ℂ) (b b' : ℝ) :
    ⁅(⟨0, β, b⟩ : AN m), (⟨0, β', b'⟩ : AN m)⁆ = (⟨0, 0, 2 * (hip β β').im⟩ : AN m)

theorem heis_center {g : AN m} (hg : g ∈ heis m) :
    (∀ h ∈ heis m, g * h = h * g) ↔ g.β = 0

theorem heis_simply_transitive {h : ℝ} {z : Fin (m + 2 + 1) → ℂ} (hz : z ∈ horosphere pInf h) :
    (∀ g ∈ heis m, ∀ c : ℂ, ‖c‖ = 1 → c • g.act z ∈ horosphere pInf h) ∧
      ∀ w ∈ horosphere pInf h, ∃! g : AN m, g ∈ heis m ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ w = c • g.act z
```

## Definition 2.1, the properties of horocycles

A horocycle has constant curvatures, and `p_∞` is its only ideal endpoint. The horocycles of a totally real `ℝH²` have the geodesic
curvature 1, and those of a complex line `ℂH¹` have the geodesic curvature 2.

```lean
-- Horocycle.lean
theorem IsHorocycle.homogeneous {p : Fin (n + 1) → ℂ} {γ : ℝ → Fin (n + 1) → ℂ}
    (h : IsHorocycle p γ) (t : ℝ) : ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, M.det = 1 ∧
      (∀ v w, form (M *ᵥ v) (M *ᵥ w) = form v w) ∧
      ∀ s, ∃ c : ℂ, ‖c‖ = 1 ∧ γ (s + t) = c • M *ᵥ γ s

theorem IsHorocycle.tendsToIdeal {p : Fin (n + 1) → ℂ} {γ : ℝ → Fin (n + 1) → ℂ}
    (h : IsHorocycle p γ) (h0 : form (γ 0) (γ 0) = -1) :
    TendsToIdeal γ atTop p ∧ TendsToIdeal γ atBot p

theorem IsHorocycle.only_end {p q : Fin (n + 1) → ℂ} {γ : ℝ → Fin (n + 1) → ℂ}
    (h : IsHorocycle p γ) (h0 : form (γ 0) (γ 0) = -1)
    (hq : TendsToIdeal γ atTop q ∨ TendsToIdeal γ atBot q) :
    HasOneIdealEnd γ ∧ ∃ c : ℂ, c ≠ 0 ∧ q = c • p

theorem heis_horocycle {β : Fin (m + 1) → ℂ} {b : ℝ} (h : β ≠ 0 ∨ b ≠ 0)
    (z : Fin (m + 2 + 1) → ℂ) : IsHorocycle pInf fun s : ℝ => an 0 ((s : ℂ) • β) (s * b) z

def HasCurvature (γ : ℝ → Fin (n + 1) → ℂ) (κ : ℝ) : Prop :=
  0 ≤ κ ∧ ∃ γ' T' : ℝ → Fin (n + 1) → ℂ, (∀ s, HasDerivAt γ (γ' s) s) ∧
    (∀ s, HasDerivAt (fun s => hor (γ s) (γ' s)) (T' s) s) ∧
    (∀ s, cmet (γ s) (γ' s) (γ' s) = 1) ∧
    ∀ s, form (covLift (γ s) (γ' s) (hor (γ s) (γ' s)) (T' s))
      (covLift (γ s) (γ' s) (hor (γ s) (γ' s)) (T' s)) = ((κ ^ 2 : ℝ) : ℂ)

theorem horocycle_real :
    let γ := fun s : ℝ => lift 0 (Pi.single 0 (s : ℂ) : Fin (m + 1) → ℂ) 0
    IsHorocycle pInf γ ∧ (∀ s, ∃ a b c : ℝ, γ s = (a : ℂ) • pInf + (b : ℂ) • eVec +
      (c : ℂ) • oVec) ∧ HasCurvature γ 1

theorem horocycle_complex :
    let γ := fun s : ℝ => lift 0 (0 : Fin (m + 1) → ℂ) s
    IsHorocycle pInf γ ∧ (∀ s, ∃ a b : ℂ, γ s = a • pInf + b • oVec) ∧ HasCurvature γ 2
```

## Lemma 2.1, the helix and its linear system

A holomorphic helix of proper order 3 in `ℂH²(-4)` with the curvatures `κ₁, κ₂`, `K = √(κ₁²+κ₂²)`. The proof reduces the Frenet
equations to a linear system with a constant matrix `A` that is skew for the form of signature `(1,2)`, and whose
characteristic polynomial at `iλ` is `-i` times `λ³ - Kλ² + λ - κ₂²/K`.

```lean
-- Helix.lean
noncomputable def covD (γ X : ℝ → Fin 3 → ℂ) (s : ℝ) : Fin 3 → ℂ :=
  deriv X s + form (γ s) (deriv X s) • γ s

structure IsHolomorphicHelix (κ₁ κ₂ : ℝ) (γ : ℝ → Fin 3 → ℂ) (V : Fin 3 → ℝ → Fin 3 → ℂ) :
    Prop where
  point : ∀ s, form (γ s) (γ s) = -1
  tangent : ∀ s, HasDerivAt γ (V 0 s) s
  differentiable : ∀ i, Differentiable ℝ (V i)
  horizontal : ∀ i s, form (γ s) (V i s) = 0
  orthonormal : ∀ i j s, (form (V i s) (V j s)).re = if i = j then 1 else 0
  frenet₁ : ∀ s, covD γ (V 0) s = (κ₁ : ℂ) • V 1 s
  frenet₂ : ∀ s, covD γ (V 1) s = -(κ₁ : ℂ) • V 0 s + (κ₂ : ℂ) • V 2 s
  frenet₃ : ∀ s, covD γ (V 2) s = -(κ₂ : ℂ) • V 1 s
  holomorphic : ∀ i j, ∃ c : ℝ, ∀ s, (form (V i s) (I • V j s)).re = c

noncomputable def bigK (κ₁ κ₂ : ℝ) : ℝ := √(κ₁ ^ 2 + κ₂ ^ 2)

theorem helix_torsion (H : IsHolomorphicHelix κ₁ κ₂ γ V) (h1 : 0 < κ₁) (h2 : 0 < κ₂) (s : ℝ) :
    (form (V 0 s) (I • V 2 s)).re = 0 ∧
      |(form (V 0 s) (I • V 1 s)).re| = κ₁ / bigK κ₁ κ₂ ∧
      |(form (V 1 s) (I • V 2 s)).re| = κ₂ / bigK κ₁ κ₂

theorem helix_frame (H : IsHolomorphicHelix κ₁ κ₂ γ V) (h1 : 0 < κ₁) (h2 : 0 < κ₂) :
    ∃ (σ : ℝ) (ε : ℝ → Fin 3 → ℂ), (σ = 1 ∨ σ = -1) ∧ ∀ s,
      (form (ε s) (ε s) = 1 ∧ form (γ s) (ε s) = 0 ∧ form (V 0 s) (ε s) = 0) ∧
      V 1 s = (I * σ * (κ₁ / bigK κ₁ κ₂)) • V 0 s + (κ₂ / bigK κ₁ κ₂ : ℂ) • ε s ∧
      V 2 s = (I * σ) • ε s ∧ HasDerivAt γ (V 0 s) s ∧
      HasDerivAt (V 0) (γ s + (I * σ * (κ₁ ^ 2 / bigK κ₁ κ₂)) • V 0 s +
        (κ₁ * κ₂ / bigK κ₁ κ₂ : ℂ) • ε s) s ∧
      HasDerivAt ε (-(κ₁ * κ₂ / bigK κ₁ κ₂ : ℂ) • V 0 s +
        (I * σ * (κ₂ ^ 2 / bigK κ₁ κ₂)) • ε s) s

noncomputable def helixMatrix (κ₁ κ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0;
    1, I * (κ₁ ^ 2 / bigK κ₁ κ₂), -(κ₁ * κ₂ / bigK κ₁ κ₂);
    0, κ₁ * κ₂ / bigK κ₁ κ₂, I * (κ₂ ^ 2 / bigK κ₁ κ₂)]

noncomputable def helixCubic (κ₁ κ₂ : ℝ) (x : ℂ) : ℂ :=
  x ^ 3 - bigK κ₁ κ₂ * x ^ 2 + x - κ₂ ^ 2 / bigK κ₁ κ₂

theorem helix_skew (κ₁ κ₂ : ℝ) (v w : Fin 3 → ℂ) :
    form (helixMatrix κ₁ κ₂ *ᵥ v) w + form v (helixMatrix κ₁ κ₂ *ᵥ w) = 0

theorem charpoly_helix {κ₁ κ₂ : ℝ} (h1 : 0 < κ₁) (x : ℂ) :
    ((I * x) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - helixMatrix κ₁ κ₂).det =
      -I * helixCubic κ₁ κ₂ x
```

```lean
-- HelixExists.lean
theorem exists_helix (h1 : 0 < κ₁) (κ₂ : ℝ) :
    ∃ γ V, IsHolomorphicHelix κ₁ κ₂ γ V
```

## Lemma 2.1, the three behaviours

If the roots of the cubic are real and distinct, the helix is bounded; if two roots are non-real, it is unbounded with two ideal
endpoints; if a root is repeated, it is unbounded with exactly one.

```lean
-- HyperbolicModel.lean
def IsBoundedCurve (γ : ℝ → Fin (n + 1) → ℂ) : Prop := ∃ C : ℝ, ∀ s t, hdist (γ s) (γ t) ≤ C

def TendsToIdeal (γ : ℝ → Fin (n + 1) → ℂ) (l : Filter ℝ) (p : Fin (n + 1) → ℂ) : Prop :=
  p ≠ 0 ∧ form p p = 0 ∧ ∃ c : ℝ → ℂ, Tendsto (fun s => c s • γ s) l (𝓝 p)

def HasTwoIdealEnds (γ : ℝ → Fin (n + 1) → ℂ) : Prop :=
  ∃ p q, TendsToIdeal γ atTop p ∧ TendsToIdeal γ atBot q ∧ ∀ c : ℂ, q ≠ c • p

def HasOneIdealEnd (γ : ℝ → Fin (n + 1) → ℂ) : Prop :=
  ∃ p, TendsToIdeal γ atTop p ∧ TendsToIdeal γ atBot p

theorem TendsToIdeal.unique {γ : ℝ → Fin (n + 1) → ℂ} {l : Filter ℝ} [l.NeBot]
    {p q : Fin (n + 1) → ℂ} (hp : TendsToIdeal γ l p) (hq : TendsToIdeal γ l q) :
    ∃ c : ℂ, c ≠ 0 ∧ q = c • p

theorem ends_exclusive {γ : ℝ → Fin (n + 1) → ℂ} (hγ : ∀ s, form (γ s) (γ s) = -1) :
    (IsBoundedCurve γ → ¬ HasTwoIdealEnds γ ∧ ¬ HasOneIdealEnd γ) ∧
      (HasTwoIdealEnds γ → ¬ HasOneIdealEnd γ)
```

```lean
-- HelixRoots.lean
def RealDistinct (κ₁ κ₂ : ℝ) : Prop := ∃ a b c : ℝ, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
  ∀ x : ℂ, helixCubic κ₁ κ₂ x = (x - a) * (x - b) * (x - c)

def NonRealPair (κ₁ κ₂ : ℝ) : Prop := ∃ z : ℂ, z.im ≠ 0 ∧ helixCubic κ₁ κ₂ z = 0

def RepeatedRoot (κ₁ κ₂ : ℝ) : Prop :=
  ∃ a b : ℂ, ∀ x : ℂ, helixCubic κ₁ κ₂ x = (x - a) ^ 2 * (x - b)

theorem cubic_cases (κ₁ κ₂ : ℝ) :
    RealDistinct κ₁ κ₂ ∨ NonRealPair κ₁ κ₂ ∨ RepeatedRoot κ₁ κ₂
```

```lean
-- HelixTrichotomy.lean
theorem helix_trichotomy (H : IsHolomorphicHelix κ₁ κ₂ γ V) (h1 : 0 < κ₁) (h2 : 0 < κ₂) :
    (RealDistinct κ₁ κ₂ → IsBoundedCurve γ) ∧
      (NonRealPair κ₁ κ₂ → ¬ IsBoundedCurve γ ∧ HasTwoIdealEnds γ) ∧
      (RepeatedRoot κ₁ κ₂ → ¬ IsBoundedCurve γ ∧ HasOneIdealEnd γ) ∧
      (RealDistinct κ₁ κ₂ ∨ NonRealPair κ₁ κ₂ ∨ RepeatedRoot κ₁ κ₂)

theorem helix_iff (H : IsHolomorphicHelix κ₁ κ₂ γ V) (h1 : 0 < κ₁) (h2 : 0 < κ₂) :
    (IsBoundedCurve γ ↔ RealDistinct κ₁ κ₂) ∧ (HasTwoIdealEnds γ ↔ NonRealPair κ₁ κ₂) ∧
      (HasOneIdealEnd γ ↔ RepeatedRoot κ₁ κ₂)

theorem helix_disc (H : IsHolomorphicHelix κ₁ κ₂ γ V) (h1 : 0 < κ₁) (h2 : 0 < κ₂) :
    (IsBoundedCurve γ ↔ 0 < disc κ₁ κ₂) ∧ (HasTwoIdealEnds γ ↔ disc κ₁ κ₂ < 0) ∧
      (HasOneIdealEnd γ ↔ disc κ₁ κ₂ = 0)
```

## Lemma 2.1, equation (4), and Appendix A.2: the cusp

The cubic has a triple root exactly at `(κ₁, κ₂) = (2√6/3, 1/√3)`, and there the helix is a horocycle.

```lean
-- HelixRoots.lean
theorem triple_root_iff (h1 : 0 < κ₁) (h2 : 0 < κ₂) :
    (∃ a : ℂ, ∀ x : ℂ, helixCubic κ₁ κ₂ x = (x - a) ^ 3) ↔
      κ₁ = 2 * √6 / 3 ∧ κ₂ = 1 / √3
```

```lean
-- HelixHorocycle.lean
lemma cusp_values : bigK (2 * √6 / 3) (1 / √3) = √3 ∧
    (2 * √6 / 3) ^ 2 / √3 = 8 / 9 * √3 ∧ (1 / √3) ^ 2 / √3 = 1 / 9 * √3 ∧
    (2 * √6 / 3 * (1 / √3) / √3) ^ 2 = (8 / 27 : ℝ)

noncomputable def cuspN (σ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  sysMatrix (2 * √6 / 3) (1 / √3) σ - (I * σ * (√3 / 3 : ℝ)) • 1

theorem cusp_nilpotent {σ : ℝ} (hσ : σ ^ 2 = 1) : cuspN σ ^ 3 = 0

theorem cusp_horocycle {γ : ℝ → Fin 3 → ℂ} {V : Fin 3 → ℝ → Fin 3 → ℂ}
    (H : IsHolomorphicHelix (2 * √6 / 3) (1 / √3) γ V) :
    ∃ p, IsHorocycle p γ ∧ TendsToIdeal γ atTop p ∧ TendsToIdeal γ atBot p
```

## Remark 2.1

With `S = K²` and `Q = κ₂²` the discriminant of the cubic is `Δ/S`, `Δ = (1-4Q)S² + (18Q-4)S - 27Q²`, and the discriminant of `Δ`
in `S` is `16(1-3Q)³`. For `κ₂ > 1/√3` the helix always has two ideal endpoints. For `κ₂ < 1/√3` all three behaviours
occur: small `κ₁` gives two endpoints, the zeros of `Δ` give one, and `Δ > 0` gives a bounded helix. The two branches of
`Δ = 0` meet at the cusp parameter.

```lean
-- HelixRoots.lean
noncomputable def disc (κ₁ κ₂ : ℝ) : ℝ :=
  Cubic.discr ⟨1, -bigK κ₁ κ₂, 1, -(κ₂ ^ 2 / bigK κ₁ κ₂)⟩

theorem disc_pos_iff : RealDistinct κ₁ κ₂ ↔ 0 < disc κ₁ κ₂

theorem disc_neg_iff : NonRealPair κ₁ κ₂ ↔ disc κ₁ κ₂ < 0

theorem disc_zero_iff : RepeatedRoot κ₁ κ₂ ↔ disc κ₁ κ₂ = 0

def bigDelta (S Q : ℝ) : ℝ := (1 - 4 * Q) * S ^ 2 + (18 * Q - 4) * S - 27 * Q ^ 2

theorem disc_eq (h1 : 0 < κ₁) :
    disc κ₁ κ₂ = bigDelta (κ₁ ^ 2 + κ₂ ^ 2) (κ₂ ^ 2) / (κ₁ ^ 2 + κ₂ ^ 2)

theorem bigDelta_disc (Q : ℝ) :
    discrim (1 - 4 * Q) (18 * Q - 4) (-(27 * Q ^ 2)) = 16 * (1 - 3 * Q) ^ 3

theorem regime_above_cusp (h1 : 0 < κ₁) (h2 : 1 / √3 < κ₂) : NonRealPair κ₁ κ₂

theorem regimes_below_cusp (h2 : 0 < κ₂) (h3 : κ₂ < 1 / √3) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ κ₁, 0 < κ₁ → κ₁ < δ → NonRealPair κ₁ κ₂) ∧
      (∃ κ₁ : ℝ, 0 < κ₁ ∧ RepeatedRoot κ₁ κ₂) ∧ ∃ κ₁ : ℝ, 0 < κ₁ ∧ RealDistinct κ₁ κ₂

theorem branches :
    (∀ Q S : ℝ, 1 / 4 < Q → Q < 1 / 3 → (bigDelta S Q = 0 ↔
      S = (9 * Q - 2 + 2 * √(1 - 3 * Q) ^ 3) / (4 * Q - 1) ∨
        S = (9 * Q - 2 - 2 * √(1 - 3 * Q) ^ 3) / (4 * Q - 1))) ∧
      ∀ S : ℝ, bigDelta S (1 / 3) = 0 ↔ S = 3
```

```lean
-- HelixExists.lean
theorem remark_regimes :
    (∀ κ₁ κ₂ γ V, 0 < κ₁ → 1 / √3 < κ₂ → IsHolomorphicHelix κ₁ κ₂ γ V → HasTwoIdealEnds γ) ∧
      ∀ κ₂, 0 < κ₂ → κ₂ < 1 / √3 →
        (∃ δ : ℝ, 0 < δ ∧ ∀ κ₁ γ V, 0 < κ₁ → κ₁ < δ → IsHolomorphicHelix κ₁ κ₂ γ V →
          HasTwoIdealEnds γ) ∧
        (∃ κ₁ γ V, 0 < κ₁ ∧ IsHolomorphicHelix κ₁ κ₂ γ V ∧ HasTwoIdealEnds γ) ∧
        (∃ κ₁ γ V, 0 < κ₁ ∧ IsHolomorphicHelix κ₁ κ₂ γ V ∧ HasOneIdealEnd γ) ∧
        ∃ κ₁ γ V, 0 < κ₁ ∧ IsHolomorphicHelix κ₁ κ₂ γ V ∧ IsBoundedCurve γ
```

## Lemma 3.1, the orbits of codimension one

In the solvable model `ℂHⁿ ≅ AN` the codimension-one orbits of connected closed subgroups form, up to isometry, a one-parameter family. Lean: the connected
group with the Lie algebra of a closed subgroup of the dimension `2n - 1` is the Heisenberg group, whose orbits are horospheres, or
a group `eqd ξ q`, whose orbits are congruent to the hypersurfaces `M_r`, `r ≥ 0`.

```lean
-- LieClassification.lean
abbrev LAN (m : ℕ) : Type := ℝ × (Fin (m + 1) → ℂ) × ℝ

theorem finrank_LAN : finrank ℝ (LAN m) = 2 * (m + 2)

noncomputable def anExp (X : LAN m) : AN m :=
  ⟨X.1, (phiE X.1 : ℂ) • X.2.1, phiE (2 * X.1) * X.2.2⟩

theorem anExp_add (X : LAN m) (s t : ℝ) :
    anExp ((s + t) • X) = anExp (s • X) * anExp (t • X)

noncomputable def adAN (g : AN m) (X : LAN m) : LAN m :=
  (X.1, (Real.exp g.τ : ℂ) • X.2.1 - (X.1 : ℂ) • g.β,
    Real.exp g.τ ^ 2 * X.2.2 - 2 * X.1 * g.b + 2 * Real.exp g.τ * (hip g.β X.2.1).im)

theorem conj_anExp (g : AN m) (X : LAN m) : g * anExp X * g⁻¹ = anExp (adAN g X)

noncomputable def brAN (X Y : LAN m) : LAN m :=
  (0, (X.1 : ℂ) • Y.2.1 - (Y.1 : ℂ) • X.2.1,
    2 * X.1 * Y.2.2 - 2 * Y.1 * X.2.2 + 2 * (hip X.2.1 Y.2.1).im)

theorem hasDerivAt_adAN (X Y : LAN m) :
    HasDerivAt (fun s : ℝ => adAN (anExp (s • X)) Y) (brAN X Y) 0

noncomputable def lieAlg (H : Subgroup (AN m)) (hH : IsClosed (H : Set (AN m))) :
    Submodule ℝ (LAN m) where
  carrier := {X | ∀ s : ℝ, anExp (s • X) ∈ H}
  zero_mem' s := by rw [smul_zero, anExp_zero]; exact H.one_mem
  smul_mem' r X hX s := by rw [smul_smul]; exact hX _
  add_mem' {X Y} hX hY t := by
    have h1 : Tendsto (fun k : ℕ => anExp (t • logQ X Y (t / ((k : ℝ) + 1)))) atTop
        (𝓝 (anExp (t • (X + Y)))) := by
      have h2 : Tendsto (fun k : ℕ => t / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      rw [← logQ_zero]
      exact (continuous_anExp.tendsto _).comp
        ((((continuous_logQ X Y).tendsto 0).comp h2).const_smul t)
    refine hH.mem_of_tendsto h1 (Eventually.of_forall fun k => ?_)
    have h3 : ((k + 1 : ℕ) : ℝ) • (t / ((k : ℝ) + 1)) • logQ X Y (t / ((k : ℝ) + 1)) =
        t • logQ X Y (t / ((k : ℝ) + 1)) := by
      rw [smul_smul]; congr 1; push_cast; field_simp
    rw [← h3, anExp_nsmul, anExp_logQ]
    exact H.pow_mem (H.mul_mem (hX _) (hY _)) _

theorem lieAlg_br {H : Subgroup (AN m)} {hH : IsClosed (H : Set (AN m))} {X Y : LAN m}
    (hX : X ∈ lieAlg H hH) (hY : Y ∈ lieAlg H hH) : brAN X Y ∈ lieAlg H hH

theorem subalgebra_codimOne {p : Submodule ℝ (LAN m)} (hp : finrank ℝ p + 1 = finrank ℝ (LAN m))
    (hb : ∀ X ∈ p, ∀ Y ∈ p, brAN X Y ∈ p) :
    (∀ X, X ∈ p ↔ X.1 = 0) ∨ ∃ (ξ : Fin (m + 1) → ℂ) (q : ℝ), nsq ξ = 1 ∧
      ∀ X, X ∈ p ↔ (hip ξ X.2.1).re = q * X.1

noncomputable def eqd (ξ : Fin (m + 1) → ℂ) (q : ℝ) : Subgroup (AN m) where
  carrier := {g | (hip ξ g.β).re = q * (Real.exp g.τ - 1)}
  one_mem' := by
    change (hip ξ 0).re = q * (Real.exp 0 - 1)
    rw [AN.hip_zero_right, Real.exp_zero, zero_re]; ring
  mul_mem' {g h} hg hh := by
    change (hip ξ ((Real.exp g.τ : ℂ) • h.β + g.β)).re = q * (Real.exp (g.τ + h.τ) - 1)
    rw [hip_add_right, hip_smul_right, add_re, re_ofReal_mul, Real.exp_add,
      show (hip ξ h.β).re = _ from hh, show (hip ξ g.β).re = _ from hg]; ring
  inv_mem' {g} hg := by
    change (hip ξ ((-Real.exp (-g.τ) : ℂ) • g.β)).re = q * (Real.exp (-g.τ) - 1)
    rw [← ofReal_neg, hip_smul_right, re_ofReal_mul, show (hip ξ g.β).re = _ from hg]
    linear_combination -q * exp_neg_mul g.τ

theorem isClosed_eqd (ξ : Fin (m + 1) → ℂ) (q : ℝ) : IsClosed (eqd ξ q : Set (AN m))

theorem closed_codimOne {H : Subgroup (AN m)} (hH : IsClosed (H : Set (AN m)))
    (hd : finrank ℝ (lieAlg H hH) + 1 = finrank ℝ (LAN m)) :
    anExp '' (lieAlg H hH : Set (LAN m)) = heis m ∨ ∃ (ξ : Fin (m + 1) → ℂ) (q : ℝ), nsq ξ = 1 ∧
      anExp '' (lieAlg H hH : Set (LAN m)) = eqd ξ q

theorem finrank_lieAlg (h : IsClosed (heis m : Set (AN m))) {ξ : Fin (m + 1) → ℂ}
    (hξ : nsq ξ = 1) (q : ℝ) :
    finrank ℝ (lieAlg (heis m) h) + 1 = finrank ℝ (LAN m) ∧
      finrank ℝ (lieAlg (eqd ξ q) (isClosed_eqd ξ q)) + 1 = finrank ℝ (LAN m)

theorem eqd_orbit {ξ : Fin (m + 1) → ℂ} (hξ : nsq ξ = 1) (q : ℝ) {z : Fin (m + 2 + 1) → ℂ}
    (hz : form z z = -1) : ∃ r : ℝ, 0 ≤ r ∧
      ∃ Φ : (Fin (m + 2 + 1) → ℂ) →ₗ[ℂ] (Fin (m + 2 + 1) → ℂ),
        (∀ x y, form (Φ x) (Φ y) = form x y) ∧ Φ pInf = pInf ∧ Function.Bijective Φ ∧
        ∀ w, (∃ g ∈ eqd ξ q, ∃ c : ℂ, ‖c‖ = 1 ∧ w = c • g.act z) ↔ Φ w ∈ Mr m r
```

## Lemma 3.1 (1) and (2): `HR` and `M_r`

`HR` is a minimal homogeneous ruled real hypersurface and not a Hopf hypersurface. `M_r` is the equidistant hypersurface at the
distance `r` from `HR`, and it is neither Hopf nor ruled. Here `n ≥ 2`. For `n = 1` every regular
curve is a Hopf hypersurface.

```lean
-- LieHypersurface.lean
noncomputable def covLift (z z' X X' : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  hor z (X' + form z z' • X)

theorem covLift_smul {γ X : ℝ → Fin (n + 1) → ℂ} {γ' X' : Fin (n + 1) → ℂ} {c : ℝ → ℂ} {c' : ℂ}
    {s : ℝ} (hγ : HasDerivAt γ γ' s) (hX : HasDerivAt X X' s) (hc : HasDerivAt c c' s)
    (h1 : form (γ s) (γ s) = -1) (h2 : ∀ s, ‖c s‖ = 1) : ∃ γ'' X'',
      HasDerivAt (fun s => c s • γ s) γ'' s ∧ HasDerivAt (fun s => c s • X s) X'' s ∧
      covLift (c s • γ s) γ'' (c s • X s) X'' = c s • covLift (γ s) γ' (X s) X'

structure IsUnitNormal (F N : E → Fin (n + 1) → ℂ) : Prop where
  horizontal : ∀ x, form (F x) (N x) = 0
  unit : ∀ x, form (N x) (N x) = 1
  normal : ∀ x ξ, (form (N x) (hor (F x) (fderiv ℝ F x ξ))).re = 0

noncomputable def dNormal (F N : E → Fin (n + 1) → ℂ) (x ξ : E) : Fin (n + 1) → ℂ :=
  covLift (F x) (fderiv ℝ F x ξ) (N x) (fderiv ℝ N x ξ)

def IsHopfAt (F N : E → Fin (n + 1) → ℂ) (x : E) : Prop :=
  ∃ (l : ℝ) (ξ : E), hor (F x) (fderiv ℝ F x ξ) = I • N x ∧
    dNormal F N x ξ = (l : ℂ) • I • N x

noncomputable def meanCurv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F N : (ι → ℝ) → Fin (n + 1) → ℂ) (x : ι → ℝ) : ℝ :=
  trace ((pullMetric F x)⁻¹ *
    of fun i j => cmet (F x) (dNormal F N x (Pi.single i 1)) (fderiv ℝ F x (Pi.single j 1)))

noncomputable def nMr (r : ℝ) (x : Idx m → ℝ) : Fin (m + 2 + 1) → ℂ :=
  ((Real.cosh r)⁻¹ : ℂ) • (eVec + (Real.sinh r : ℂ) • param r x - (x (some (some none)) * I) • pInf)

theorem isUnitNormal_nMr (r : ℝ) : IsUnitNormal (param (m := m) r) (nMr r)

theorem dNormal_Mr (r : ℝ) (x ξ : Idx m → ℝ) : dNormal (param r) (nMr r) x ξ =
    ((Real.sinh r / Real.cosh r : ℝ) : ℂ) • hor (param r x) (fderiv ℝ (param r) x ξ) -
      ((Real.exp (-x none) * ξ (some (some none)) / Real.cosh r : ℝ) : ℂ) •
        I • vA (x none) (param r x) + (omv r x ξ : ℂ) • I • nMr r x

theorem dNormal_jN (r : ℝ) (x : Idx m → ℝ) : dNormal (param r) (nMr r) x (jN r x) =
    ((2 * (Real.sinh r / Real.cosh r) : ℝ) : ℂ) • I • nMr r x -
      (((Real.cosh r ^ 2)⁻¹ : ℝ) : ℂ) • I • vA (x none) (param r x)

theorem Mr_not_hopf (r : ℝ) (x : Idx m → ℝ) : ¬ IsHopfAt (param r) (nMr r) x

theorem meanCurv_Mr (r : ℝ) (x : Idx m → ℝ) :
    meanCurv (param r) (nMr r) x = 2 * (m + 2 : ℕ) * (Real.sinh r / Real.cosh r)

theorem minimal_iff (r : ℝ) : (∀ x : Idx m → ℝ, meanCurv (param r) (nMr r) x = 0) ↔ r = 0

theorem hopf_of_dim_one {F N : ℝ → Fin 2 → ℂ} (hF : ∀ x, form (F x) (F x) = -1)
    (hd : Differentiable ℝ F) (hN : Differentiable ℝ N) (h : IsUnitNormal F N) (x : ℝ)
    (h0 : hor (F x) (fderiv ℝ F x 1) ≠ 0) : IsHopfAt F N x
```

```lean
-- LieDeformation.lean
def IsRuled (M : Set (Fin (n + 1) → ℂ)) : Prop :=
  ∀ z ∈ M, ∃ q, form q q = 1 ∧ form q z = 0 ∧ ∀ w, form w w = -1 → form q w = 0 → w ∈ M

theorem ruled_zero : IsRuled (Mr m 0)

theorem Mr_no_geodesic {r : ℝ} (hr : r ≠ 0) {z₀ u : Fin (m + 2 + 1) → ℂ} (h0 : form z₀ z₀ = -1)
    {a b : ℝ} (hab : a < b) :
    ¬ ∀ s ∈ Ioo a b, (Real.cosh s : ℂ) • z₀ + (Real.sinh s : ℂ) • u ∈ Mr m r

theorem Mr_ruled_iff (r : ℝ) : IsRuled (Mr m r) ↔ r = 0
```

## Lemma 3.1 (3): the horosphere

The horosphere is a Hopf hypersurface. It carries the Heisenberg group (Definition 2.1 above) and is foliated by horocycles
(Proposition 1.1 above).

```lean
-- LieHypersurface.lean
noncomputable def horo (a : ℝ) (x : (Fin (m + 1) → ℂ) × ℝ) : Fin (m + 2 + 1) → ℂ := lift a x.1 x.2

theorem dNormal_horo (a : ℝ) :
    IsUnitNormal (horo (m := m) a) (fun x => vA a (horo a x)) ∧
      ∀ x ξ : (Fin (m + 1) → ℂ) × ℝ, dNormal (horo a) (fun x => vA a (horo a x)) x ξ =
        -hor (horo a x) (fderiv ℝ (horo a) x ξ) -
          ((form (I • vA a (horo a x)) (hor (horo a x) (fderiv ℝ (horo a) x ξ))).re : ℂ) •
            I • vA a (horo a x)

theorem horo_hopf (a : ℝ) (x : (Fin (m + 1) → ℂ) × ℝ) :
    IsHopfAt (horo a) (fun x => vA a (horo a x)) x
```

## Lemma 3.1, the deformation and the focal points

The deformation is continuous in the smooth topology on the space of hypersurfaces, and each `M_r` lacks focal submanifolds.

```lean
-- LieDeformation.lean
theorem contDiff_deformation :
    ContDiff ℝ ⊤ fun q : ℝ × (Idx m → ℝ) => param q.1 q.2

noncomputable def graphMr (q : ℝ × (Fin (m + 1) → ℂ) × ℝ) : Fin (m + 2 + 1) → ℂ :=
  lift (Real.log (1 + q.1 * (q.2.1 0).re)) q.2.1 q.2.2

theorem smooth_limit :
    IsOpen {q : ℝ × (Fin (m + 1) → ℂ) × ℝ | 0 < 1 + q.1 * (q.2.1 0).re} ∧
      ContDiffOn ℝ ⊤ (graphMr (m := m)) {q | 0 < 1 + q.1 * (q.2.1 0).re} ∧
      (∀ x : (Fin (m + 1) → ℂ) × ℝ, graphMr (0, x) = lift 0 x.1 x.2) ∧
      ∀ r : ℝ, 0 < r → MrBase m r = {z | ∃ (c : ℂ) (x : (Fin (m + 1) → ℂ) × ℝ), ‖c‖ = 1 ∧
        0 < 1 + (Real.sinh r)⁻¹ * (x.1 0).re ∧ z = c • graphMr ((Real.sinh r)⁻¹, x)}

noncomputable def flow (r s : ℝ) (x : Idx m → ℝ) : Idx m → ℝ
  | none => x none + Real.log (Real.cosh r / Real.cosh (r + s))
  | some none => x (some none) - x (some (some none)) * shift r s x
  | some (some j) => x (some (some j))

theorem normal_geodesic (r s : ℝ) (x : Idx m → ℝ) :
    (Real.cosh s : ℂ) • param r x + (Real.sinh s : ℂ) • nMr r x =
      param (r + s) (flow r s x)

theorem flow_flow (r s : ℝ) (x : Idx m → ℝ) : flow (r + s) (-s) (flow r s x) = x

theorem no_focal_points (r s : ℝ) (x : Idx m → ℝ) {ξ : Idx m → ℝ} (hξ : ξ ≠ 0) :
    let G := fun x : Idx m → ℝ =>
      (Real.cosh s : ℂ) • param r x + (Real.sinh s : ℂ) • nMr r x
    0 < cmet (G x) (fderiv ℝ G x ξ) (fderiv ℝ G x ξ)
```

## Section 4.3, equation (7), and Appendix A.1: the Weyl vector of `F₄`

The 24 positive roots of `F₄` are `e_i ± e_j`, `e_i` and `½(e₁ ± e₂ ± e₃ ± e₄)`. Half of their sum is
`ρ = (11/2, 5/2, 3/2, 1/2)`, and `⟨ρ, α^∨⟩ = 1` for the simple roots `α`.

```lean
-- WeylVector.lean
def longRoots : Finset (Fin 4 → ℚ) :=
  (univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2).biUnion fun p =>
    {Pi.single p.1 1 + Pi.single p.2 1, Pi.single p.1 1 - Pi.single p.2 1}

def unitRoots : Finset (Fin 4 → ℚ) := univ.image fun i => Pi.single i 1

def spinorRoots : Finset (Fin 4 → ℚ) :=
  (({1, -1} : Finset ℚ) ×ˢ ({1, -1} : Finset ℚ) ×ˢ ({1, -1} : Finset ℚ)).image fun s =>
    (1 / 2 : ℚ) • ![1, s.1, s.2.1, s.2.2]

def posRootsF4 : Finset (Fin 4 → ℚ) := longRoots ∪ unitRoots ∪ spinorRoots

def posRootsB4 : Finset (Fin 4 → ℚ) := longRoots ∪ unitRoots

def allRoots (P : Finset (Fin 4 → ℚ)) : Finset (Fin 4 → ℚ) := P ∪ P.image fun a => -a

def coroot (x a : Fin 4 → ℚ) : ℚ := 2 * (x ⬝ᵥ a) / (a ⬝ᵥ a)

def simpleF4 : Fin 4 → Fin 4 → ℚ :=
  ![![0, 1, -1, 0], ![0, 0, 1, -1], ![0, 0, 0, 1], ![1 / 2, -1 / 2, -1 / 2, -1 / 2]]

theorem card_posRoots : longRoots.card = 12 ∧ unitRoots.card = 4 ∧ spinorRoots.card = 8 ∧
    posRootsF4.card = 24 ∧ (allRoots posRootsF4).card = 48

def IsRootSet (R : Finset (Fin 4 → ℚ)) : Prop :=
  (∀ a ∈ R, a ≠ 0 ∧ ∀ b ∈ R, b - coroot b a • a ∈ R ∧ (∃ m : ℤ, coroot b a = m) ∧
    ((∃ c : ℚ, b = c • a) → b = a ∨ b = -a)) ∧
  Submodule.span ℚ (R : Set (Fin 4 → ℚ)) = ⊤

theorem root_system : IsRootSet (allRoots posRootsF4)

theorem positive_system : (∀ i, simpleF4 i ∈ posRootsF4) ∧
    ∀ a ∈ posRootsF4, ∃ n : Fin 4 → ℕ, a = ∑ i, n i • simpleF4 i

theorem cartan_matrix : ∀ i j, coroot (simpleF4 i) (simpleF4 j) = CartanMatrix.F₄ i j

def halfSum (P : Finset (Fin 4 → ℚ)) : Fin 4 → ℚ := (1 / 2 : ℚ) • ∑ a ∈ P, a

theorem rhoF4 : halfSum posRootsF4 = ![11 / 2, 5 / 2, 3 / 2, 1 / 2]

theorem rho_coroot (x : Fin 4 → ℚ) :
    (∀ i, coroot x (simpleF4 i) = 1) ↔ x = halfSum posRootsF4
```

## Table 2, the four channels

The components of `ρ` are `(n-1)/2` for `ℝHⁿ`, `n = 2, 4, 6, 12`; the numbers `α = (k-1)/2` and `2 - k`.

```lean
-- WeylVector.lean
def rhoHyp (n : ℕ) : ℚ := (n - 1) / 2

def pathA (j : Fin 4) : ℚ := halfSum posRootsF4 j.rev

theorem channels : (∀ j, pathA j = ![1 / 2, 3 / 2, 5 / 2, 11 / 2] j) ∧
    (∀ j, (pathA j - 1) / 2 = ![-1 / 4, 1 / 4, 3 / 4, 9 / 4] j) ∧
    (∀ j, 2 - pathA j = ![3 / 2, 1 / 2, -1 / 2, -7 / 2] j) ∧
    ∀ j, pathA j = rhoHyp (![2, 4, 6, 12] j)
```

## Proposition 4.1

`k ↦ 2 - k` exchanges `3/2` and `1/2`: `ξ_{3/2} : H_{3/2} → S_{1/2}` and `ξ_{1/2} : H_{1/2} → S_{3/2}`. `S_{-1/2} = S_{-7/2} = 0`. Hence
`ξ_{5/2}` and `ξ_{11/2}` vanish, `H_{5/2} = M^!_{5/2}` and `H_{11/2} = M^!_{11/2}`. The kernel of `ξ_k` is `M_k^!`.

```lean
-- NegativeWeight.lean
theorem cuspForm_eq_zero [Γ.FiniteIndex] (hw : w < 0) (hg : IsCuspForm w ν Γ g) {τ : ℂ}
    (hτ : 0 < τ.im) : g τ = 0

structure HasCuspidalShadow (k : ℝ) (ν : SL(2, ℤ) → ℂ) (Γ : Subgroup SL(2, ℤ)) (F : ℂ → ℂ) :
    Prop where
  harmonic : IsHarmonicMaass k ν Γ F
  shadow : IsCuspForm (2 - k) (fun γ => conj (ν γ)) Γ (xi k F)

structure IsWeaklyHolomorphic (k : ℝ) (ν : SL(2, ℤ) → ℂ) (Γ : Subgroup SL(2, ℤ)) (F : ℂ → ℂ) :
    Prop where
  holo : DifferentiableOn ℂ F upperHalfPlaneSet
  law : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → F (act γ τ) = ν γ * den γ τ ^ (k : ℂ) * F τ
  growth : ∀ A : SL(2, ℤ), ∃ C c Y : ℝ, ∀ τ : ℂ, Y ≤ τ.im →
    ‖atCusp k F A τ‖ ≤ C * Real.exp (c * τ.im)

theorem ker_xi (hν : ∀ γ ∈ Γ, ‖ν γ‖ = 1) : (HasCuspidalShadow k ν Γ F ∧
    ∀ τ : ℂ, 0 < τ.im → xi k F τ = 0) ↔ IsWeaklyHolomorphic k ν Γ F

theorem xi_eq_zero [Γ.FiniteIndex] (hk : 2 < k) (hF : HasCuspidalShadow k ν Γ F) {τ : ℂ}
    (hτ : 0 < τ.im) : xi k F τ = 0

theorem harmonic_iff_weaklyHolomorphic [Γ.FiniteIndex] (hν : ∀ γ ∈ Γ, ‖ν γ‖ = 1) (hk : 2 < k) :
    HasCuspidalShadow k ν Γ F ↔ IsWeaklyHolomorphic k ν Γ F

theorem xi_duality [Γ.FiniteIndex] (hν : ∀ γ ∈ Γ, ‖ν γ‖ = 1) :
    (∀ F, HasCuspidalShadow (3 / 2) ν Γ F →
      IsCuspForm (1 / 2) (fun γ => conj (ν γ)) Γ (xi (3 / 2) F)) ∧
    (∀ F, HasCuspidalShadow (1 / 2) ν Γ F →
      IsCuspForm (3 / 2) (fun γ => conj (ν γ)) Γ (xi (1 / 2) F)) ∧
    (∀ g, IsCuspForm (-1 / 2) ν Γ g → ∀ τ : ℂ, 0 < τ.im → g τ = 0) ∧
    (∀ g, IsCuspForm (-7 / 2) ν Γ g → ∀ τ : ℂ, 0 < τ.im → g τ = 0) ∧
    (∀ F, HasCuspidalShadow (5 / 2) ν Γ F → ∀ τ : ℂ, 0 < τ.im → xi (5 / 2) F τ = 0) ∧
    (∀ F, HasCuspidalShadow (11 / 2) ν Γ F → ∀ τ : ℂ, 0 < τ.im → xi (11 / 2) F τ = 0) ∧
    (∀ F, HasCuspidalShadow (5 / 2) ν Γ F ↔ IsWeaklyHolomorphic (5 / 2) ν Γ F) ∧
    (∀ F, HasCuspidalShadow (11 / 2) ν Γ F ↔ IsWeaklyHolomorphic (11 / 2) ν Γ F)
```

## Remark 4.1

A non-zero cuspidal shadow is possible at `k = 1/2, 3/2` and impossible at `k = 5/2, 11/2`. Lean: there are non-zero cusp forms of
the weights `1/2` and `3/2`.

```lean
-- NegativeWeight.lean
theorem exists_cuspForm_bottom : ∃ ν : SL(2, ℤ) → ℂ,
    IsCuspForm (1 / 2) ν ⊤ ModularForm.eta ∧
    IsCuspForm (3 / 2) (fun γ => ν γ ^ 3) ⊤ (fun τ => ModularForm.eta τ ^ 3) ∧
    ∀ τ : ℂ, 0 < τ.im → ModularForm.eta τ ≠ 0
```

## Section 4.4, equation (8), the gap structure

The gaps of `ρ` are `1, 1, 3`. The unit gaps are `⟨ρ, α⟩` for the long simple roots. The long roots and the `e_i` form the root
system of `Spin(9)`, with the half-sum `(7/2, 5/2, 3/2, 1/2)`; the other eight positive roots are weights of the spinor
representation, with the half-sum `(2, 0, 0, 0)`.

```lean
-- WeylVector.lean
theorem gaps : halfSum posRootsF4 2 - halfSum posRootsF4 3 = 1 ∧
    halfSum posRootsF4 1 - halfSum posRootsF4 2 = 1 ∧
    halfSum posRootsF4 0 - halfSum posRootsF4 1 = 3

theorem gaps_from_roots : halfSum posRootsF4 ⬝ᵥ simpleF4 1 = 1 ∧
    halfSum posRootsF4 ⬝ᵥ simpleF4 0 = 1 ∧ halfSum posRootsF4 ⬝ᵥ simpleF4 3 = 1 / 2 ∧
    halfSum posRootsF4 0 =
      halfSum posRootsF4 1 + halfSum posRootsF4 2 + halfSum posRootsF4 3 + 1

def simpleB4 : Fin 4 → Fin 4 → ℚ :=
  ![![1, -1, 0, 0], ![0, 1, -1, 0], ![0, 0, 1, -1], ![0, 0, 0, 1]]

theorem root_system_B4 : IsRootSet (allRoots posRootsB4) ∧ (allRoots posRootsB4).card = 32 ∧
    (∀ i, simpleB4 i ∈ posRootsB4) ∧
    (∀ a ∈ posRootsB4, ∃ n : Fin 4 → ℕ, a = ∑ i, n i • simpleB4 i) ∧
    ∀ i j, coroot (simpleB4 i) (simpleB4 j) = CartanMatrix.B 4 i j

theorem rho_spin9 : halfSum posRootsB4 = ![7 / 2, 5 / 2, 3 / 2, 1 / 2] ∧
    posRootsF4 \ posRootsB4 = spinorRoots ∧ halfSum spinorRoots = ![2, 0, 0, 0] ∧
    halfSum posRootsF4 = halfSum posRootsB4 + ![2, 0, 0, 0]

theorem spinor_weights (a : Fin 4 → ℚ) :
    a ∈ allRoots spinorRoots ↔ ∀ i, a i = 1 / 2 ∨ a i = -1 / 2
```

## Table 3 and Proposition 5.1

The `F₄` path `1/2, 3/2, 5/2, 11/2` and the Hurwitz path `(2d-1)/2`, `d = 1, 2, 4, 8`, agree at the first two values and differ at
the third, `5/2` against `7/2`.

```lean
-- HurwitzTable.lean
theorem hurwitz_dims : hurwitzDim 0 = finrank ℝ ℝ ∧ hurwitzDim 1 = finrank ℝ ℂ ∧
    hurwitzDim 2 = finrank ℝ ℍ[ℝ] ∧ hurwitzDim 3 = finrank ℝ RotationSeparation.Oct
```

```lean
-- WeylVector.lean
def hurwitzDim : Fin 4 → ℕ := ![1, 2, 4, 8]

theorem hurwitzDim_eq : hurwitzDim 0 = Module.finrank ℝ ℝ ∧ hurwitzDim 1 = Module.finrank ℝ ℂ ∧
    hurwitzDim 2 = Module.finrank ℝ ℍ[ℝ]

def pathB (j : Fin 4) : ℚ := rhoHyp (2 * hurwitzDim j)

theorem two_paths : (∀ j, pathA j = ![1 / 2, 3 / 2, 5 / 2, 11 / 2] j) ∧
    (∀ j, pathB j = ![1 / 2, 3 / 2, 7 / 2, 15 / 2] j) ∧
    pathA 0 = pathB 0 ∧ pathA 1 = pathB 1 ∧ pathA 2 ≠ pathB 2 ∧ pathA 3 ≠ pathB 3
```

## Definition 6.1, `𝕂 = 𝕆`

`G_𝕆` is the identity component of the group of the linear maps of `H₃(𝕆)` that preserve the cubic norm, and `σ_𝕆` is the Cartan
involution of its Lie algebra.

```lean
-- CartanInvolution.lean
noncomputable def theta : redStr →ₗ⁅ℝ⁆ redStr where
  toFun A := ⟨-LinearMap.adjoint A.1, neg_adjoint_mem A.2⟩
  map_add' A B := Subtype.ext (by
    change -LinearMap.adjoint (A.1 + B.1) = -LinearMap.adjoint A.1 + -LinearMap.adjoint B.1
    rw [map_add, neg_add])
  map_smul' r A := Subtype.ext (by
    change -LinearMap.adjoint (r • A.1) = r • -LinearMap.adjoint A.1
    rw [map_smulₛₗ, smul_neg]; rfl)
  map_lie' {A B} := Subtype.ext (by
    change -LinearMap.adjoint (A.1 * B.1 - B.1 * A.1) =
      -LinearMap.adjoint A.1 * -LinearMap.adjoint B.1 -
        -LinearMap.adjoint B.1 * -LinearMap.adjoint A.1
    rw [map_sub, adjoint_mul, adjoint_mul, neg_mul_neg, neg_mul_neg, neg_sub])

theorem theta_theta (A : redStr) : theta (theta A) = A

theorem killing_theta_neg {A : redStr} (hA : A ≠ 0) : killingForm ℝ redStr A (theta A) < 0

theorem killing_signs : (∀ D : redStr, D.1 ∈ DerJ → D ≠ 0 → killingForm ℝ redStr D D < 0) ∧
    ∀ u : V, u ≠ 0 → 0 < killingForm ℝ redStr (mulEl u) (mulEl u)

theorem derivations_maximal (H : LieSubalgebra ℝ redStr) (h1 : ∀ D : redStr, D.1 ∈ DerJ → D ∈ H)
    (h2 : ∀ A ∈ H, A ≠ 0 → killingForm ℝ redStr A A < 0) (A : redStr) :
    A ∈ H ↔ A.1 ∈ DerJ
```

```lean
-- NormSlice.lean
noncomputable def contra (g : J ≃ₗ[ℝ] J) : J ≃ₗ[ℝ] J :=
  LinearEquiv.ofLinearMap (LinearMap.adjoint g.symm.toLinearMap)
    (LinearMap.adjoint g.toLinearMap)
    (by rw [← LinearMap.adjoint_comp, LinearEquiv.comp_symm, LinearMap.adjoint_id])
    (by rw [← LinearMap.adjoint_comp, LinearEquiv.symm_comp, LinearMap.adjoint_id])

noncomputable def groupInv : Str →* Str where
  toFun g := ⟨contra g.1, contra_mem g.2⟩
  map_one' := Subtype.ext (contra_unique fun _ _ => rfl)
  map_mul' g h := Subtype.ext (contra_mul g.1 h.1)

theorem contra_eq_self (g : Str) : groupInv g = g ↔ g.1 ∈ F4

theorem isConnected_Str : ConnectedSpace Str
```

## Table 4, the dimensions

`𝔭_𝕂` is the traceless part of `H₃(𝕂)`, of the dimension `5, 8, 14, 26`.

```lean
-- HurwitzTable.lean
-- assumes [StarModule ℝ K]
def tracelessHerm : Submodule ℝ (Matrix (Fin 3) (Fin 3) K) where
  carrier := {A | Aᴴ = A ∧ A.trace = 0}
  zero_mem' := ⟨conjTranspose_zero, trace_zero _ _⟩
  add_mem' h h' := ⟨by rw [conjTranspose_add, h.1, h'.1], by rw [trace_add, h.2, h'.2, add_zero]⟩
  smul_mem' r A h := ⟨by rw [conjTranspose_smul, h.1, star_trivial], by
    rw [trace_smul, h.2, smul_zero]⟩

-- assumes [StarModule ℝ K]
theorem finrank_tracelessHerm [Nontrivial K] [Module.Finite ℝ K]
    (h : ∀ a : K, star a = a → ∃ r : ℝ, algebraMap ℝ K r = a) :
    finrank ℝ (tracelessHerm K) = 3 * finrank ℝ K + 2

theorem table_dims : finrank ℝ (tracelessHerm ℝ) = 5 ∧ finrank ℝ (tracelessHerm ℂ) = 8 ∧
    finrank ℝ (tracelessHerm ℍ[ℝ]) = 14 ∧ finrank ℝ AlbertPairChannels.V = 26
```

## Proposition 6.1, the Cartan decomposition

The Cartan involution has the fixed-point subalgebra `𝔣₄` and the complement `𝔭 ≅ J°`, the 26-dimensional traceless part of
`H₃(𝕆)`.

```lean
-- CartanInvolution.lean
noncomputable def mulEl : V →ₗ[ℝ] redStr where
  toFun u := ⟨L (u : J), u, 0, DerJ.zero_mem, (add_zero _).symm⟩
  map_add' u v := Subtype.ext (map_add L (u : J) v)
  map_smul' r u := Subtype.ext (map_smul L r (u : J))

theorem theta_eq_self {A : redStr} : theta A = A ↔ A.1 ∈ DerJ

theorem theta_eq_neg {A : redStr} : theta A = -A ↔ ∃ u : V, A = mulEl u

theorem cartan_decomposition : finrank ℝ redStr = 78 ∧
    finrank ℝ (LinearMap.eqLocus (theta : redStr →ₗ[ℝ] redStr) LinearMap.id) = 52 ∧
    finrank ℝ (LinearMap.eqLocus (theta : redStr →ₗ[ℝ] redStr) (-LinearMap.id)) = 26 ∧
    ∀ A : redStr, ∃! p : redStr × V, theta p.1 = p.1 ∧ A = p.1 + mulEl p.2

theorem lie_rules : (∀ (D : redStr) (hD : D.1 ∈ DerJ) (u : V),
      ⁅D, mulEl u⁆ = mulEl ⟨D.1 u, DerJ.apply_mem_V hD _⟩) ∧
    ∀ u v : V, ⁅mulEl u, mulEl v⁆.1 ∈ DerJ
```

## Proposition 6.1, equation (10), the symmetric space

`E₆₍₋₂₆₎/F₄ ≅ {x ∈ H₃(𝕆) : x > 0, N(x) = 1}`, a 26-dimensional non-compact Riemannian symmetric space of rank 2. It is a different
space from `ℙ²(𝕆) = F₄/Spin(9)`, which has dimension 16 and rank 1.

```lean
-- NormSlice.lean
def slice : Set J := {x | x ∈ Om ∧ nrm x = 1}

noncomputable def PStr {y : J} (hy : y ∈ slice) : Str :=
  ⟨LinearEquiv.ofLinearMap (P y) (P (invJ y)) (P_mul_invJ (nrm_pos hy.1).ne')
    (P_invJ_mul (nrm_pos hy.1).ne'), fun z => by
      change nrm (P y z) = nrm z
      rw [nrm_P, hy.2, one_pow, one_mul]⟩

theorem polar (g : Str) : ∃ (y : J) (hy : y ∈ slice) (k : F4), ∀ x, g.1 x = (PStr hy).1 (k x)

theorem coset_homeomorph : ∃ Φ : (Str ⧸ F4.subgroupOf Str) ≃ₜ slice,
    (∀ g : Str, (Φ (QuotientGroup.mk g) : J) = g.1 1) ∧
      ∀ (g : Str) (c : Str ⧸ F4.subgroupOf Str), (Φ (g • c) : J) = g.1 (Φ c)

noncomputable def gmet (x u v : J) : ℝ := ⟪P (invJ x) u, v⟫

noncomputable def tangent (x : J) : Submodule ℝ J := LinearMap.ker (innerSL ℝ (sharp x)).toLinearMap

theorem gmet_invariant :
    (∀ x ∈ slice, ∀ y ∈ slice, ∃ g : Str, g.1 x = y) ∧
    (∀ x ∈ slice, ∀ u, u ≠ 0 → 0 < gmet x u u) ∧
    ∀ g : Str, ∀ x ∈ slice, g.1 x ∈ slice ∧ (∀ u, u ∈ tangent x ↔ g.1 u ∈ tangent (g.1 x)) ∧
      ∀ u v, gmet (g.1 x) (g.1 u) (g.1 v) = gmet x u v

theorem geodesic_symmetry :
    (∀ x ∈ slice, sharp x ∈ slice ∧ sharp (sharp x) = x ∧ (sharp x = x ↔ x = 1)) ∧
    (∀ x, HasFDerivAt sharp (crossC x) x) ∧
    (∀ x ∈ slice, ∀ u ∈ tangent x, ∀ v ∈ tangent x,
      cross x u ∈ tangent (sharp x) ∧ gmet (sharp x) (cross x u) (cross x v) = gmet x u v) ∧
    (∀ u ∈ tangent 1, cross 1 u = -u) ∧
    ∀ (g : Str) (x : J), sharp (g.1 x) = (groupInv g).1 (sharp x)

theorem finrank_tangent {x : J} (hx : x ∈ slice) : finrank ℝ (tangent x) = 26

theorem slice_not_compact : ¬ IsCompact slice

lemma isConnected_slice : IsConnected slice

theorem plane_dim {p : J} (hp : IsPrimitive p) : IsCompact (Set.range fun g : F4 => g p) ∧
    finrank ℝ (LinearMap.range ((LinearMap.applyₗ p) ∘ₗ DerJ.toSubmodule.subtype)) = 16
```

```lean
-- CartanRank.lean
lemma lie_mulEl_eq_zero (u v : V) : ⁅mulEl u, mulEl v⁆ = 0 ↔ br (u : J) v = 0

theorem rank_two :
    (∃ 𝔞 : Submodule ℝ V, finrank ℝ 𝔞 = 2 ∧ (∀ u ∈ 𝔞, ∃ d, (u : J) = diag d) ∧
      ∀ u ∈ 𝔞, ∀ v ∈ 𝔞, ⁅mulEl u, mulEl v⁆ = 0) ∧
    ∀ 𝔞 : Submodule ℝ V, (∀ u ∈ 𝔞, ∀ v ∈ 𝔞, ⁅mulEl u, mulEl v⁆ = 0) → finrank ℝ 𝔞 ≤ 2
```

```lean
-- CayleyPlane.lean
theorem plane_rank_one (hp : IsPrimitive p) (𝔞 : Submodule ℝ DerJ) (h𝔞 : 𝔞 ≤ derHalf p)
    (h : ∀ D ∈ 𝔞, ∀ E ∈ 𝔞, ⁅D, E⁆ = 0) : finrank ℝ 𝔞 ≤ 1
```

## Definition 7.1, the Sasakian structure on the horosphere

The horosphere inherits a Sasakian structure from the Kähler structure. Its Reeb field is `-JN`, and it generates the centre of the
Heisenberg group. Lean: the condition `(∇_X φ)Y = g(X,Y)ξ - η(Y)X` in place of the Kähler cone.

```lean
-- SasakianHorosphere.lean
noncomputable def tang (A w : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  w - ((form A w).re : ℂ) • A

noncomputable def phi (A w : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ := tang A (I • w)

theorem almost_contact {A v w : Fin (n + 1) → ℂ} (hA : form A A = 1) (hv : (form A v).re = 0) :
    phi A (phi A v) = -v + ((form (I • A) v).re : ℂ) • I • A ∧
      (form (phi A v) (phi A w)).re =
        (form v w).re - (form (I • A) v).re * (form (I • A) w).re ∧
      (form (I • A) (I • A)).re = 1 ∧ phi A (I • A) = 0

theorem horo_sasakian (a : ℝ) {ζ : ℝ → Fin (m + 1) → ℂ} {v : ℝ → ℝ} {ζ' : Fin (m + 1) → ℂ}
    {v' s : ℝ} (hζ : HasDerivAt ζ ζ' s) (hv : HasDerivAt v v' s) :
    let γ := fun s => horo a (ζ s, v s)
    let A := fun s => vA a (γ s)
    ∃ L X', HasDerivAt γ L s ∧ HasDerivAt (fun s => I • A s) X' s ∧
      tang (A s) (covLift (γ s) L (I • A s) X') = -phi (A s) (hor (γ s) L) ∧
      ∀ (Y : ℝ → Fin (m + 2 + 1) → ℂ) (Y' : Fin (m + 2 + 1) → ℂ), HasDerivAt Y Y' s →
        (∀ s, form (γ s) (Y s) = 0) → (∀ s, (form (A s) (Y s)).re = 0) →
        ∃ P', HasDerivAt (fun s => phi (A s) (Y s)) P' s ∧
          tang (A s) (covLift (γ s) L (phi (A s) (Y s)) P') -
              phi (A s) (tang (A s) (covLift (γ s) L (Y s) Y')) =
            ((form (hor (γ s) L) (Y s)).re : ℂ) • I • A s -
              ((form (I • A s) (Y s)).re : ℂ) • hor (γ s) L

theorem reeb_centre (a : ℝ) (ζ : Fin (m + 1) → ℂ) (v s : ℝ) :
    ((⟨0, 0, s⟩ : AN m).act (horo a (ζ, v)) = horo a (ζ, v + s)) ∧
      ∃ L, HasDerivAt (fun s : ℝ => (⟨0, 0, s⟩ : AN m).act (horo a (ζ, v))) L s ∧
        hor (horo a (ζ, v + s)) L =
          ((Real.exp (-a) ^ 2 : ℝ) : ℂ) • I • vA a (horo a (ζ, v + s))
```

## Definition 7.1, the circle fibres, and Proposition 7.1

At the cusp parameter the helix is a horocycle (`cusp_horocycle` above). The Reeb flow on the circle fibres of
`H₁^{2n+1} → ℂHⁿ` is globally defined, volume-preserving and periodic, and every orbit is a closed fibre.

```lean
-- ReebFlow.lean
def adS (n : ℕ) : Set (Fin (n + 1) → ℂ) := {z | form z z = -1}

noncomputable def reeb (t : ℝ) (z : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ := cexp (t * I) • z

theorem reeb_global : (∀ t, ∀ z ∈ adS n, reeb t z ∈ adS n) ∧
    (∀ z : Fin (n + 1) → ℂ, reeb 0 z = z) ∧
    (∀ s t (z : Fin (n + 1) → ℂ), reeb (s + t) z = reeb s (reeb t z)) ∧
    (∀ t (z : Fin (n + 1) → ℂ), HasDerivAt (fun t => reeb t z) (I • reeb t z) t) ∧
    ∀ t (z w : Fin (n + 1) → ℂ), form (reeb t z) (reeb t w) = form z w

noncomputable def coneVolume (A : Set (Fin (n + 1) → ℂ)) : ENNReal :=
  volume {w | ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∃ z ∈ A, w = (s : ℂ) • z}

theorem reeb_volume (t : ℝ) (A : Set (Fin (n + 1) → ℂ)) :
    coneVolume (reeb t '' A) = coneVolume A

theorem reeb_periodic {z : Fin (n + 1) → ℂ} (hz : z ∈ adS n) :
    (∀ s t, reeb s z = reeb t z ↔ ∃ k : ℤ, s = t + k * (2 * Real.pi)) ∧
    ∀ w ∈ adS n, (∃ t, w = reeb t z) ↔ hdist z w = 0
```

## Definition 8.1 and Lemma 8.1

A Kähler graph is a vertex set with a principal and an auxiliary graph that have no common edge. A `(p,q)`-bicolored path,
`p, q ≥ 1`, has `p` principal steps and then `q` auxiliary steps. The reverse of a bicolored path is not a bicolored path. In Lean the
two conditions are hypotheses of the theorem. Without them there are counterexamples.

```lean
-- Bicolored.lean
structure KahlerGraph (V : Type*) where
  /-- The principal graph. -/
  principal : SimpleGraph V
  /-- The auxiliary graph. -/
  auxiliary : SimpleGraph V

def KahlerGraph.IsBicolored (G : KahlerGraph V) (p q : ℕ) {n : ℕ} (v : Fin (n + 1) → V) : Prop :=
  p + q = n ∧ ∀ i : Fin n, if (i : ℕ) < p then G.principal.Adj (v i.castSucc) (v i.succ)
    else G.auxiliary.Adj (v i.castSucc) (v i.succ)

def reversePath {n : ℕ} (v : Fin (n + 1) → V) : Fin (n + 1) → V := v ∘ Fin.rev

theorem reverse_not_bicolored {G : KahlerGraph V} (hd : Disjoint G.principal G.auxiliary)
    {p q n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {v : Fin (n + 1) → V} (h : G.IsBicolored p q v)
    (p' q' : ℕ) : ¬ G.IsBicolored p' q' (reversePath v)

theorem reverse_bicolored_iff {G : KahlerGraph V} (hd : Disjoint G.principal G.auxiliary)
    {p q n : ℕ} {v : Fin (n + 1) → V} (h : G.IsBicolored p q v) :
    (∃ p' q', G.IsBicolored p' q' (reversePath v)) ↔ p = 0 ∨ q = 0

theorem reverse_false_common_edge : ∃ (G : KahlerGraph (Fin 2)) (v : Fin 3 → Fin 2),
    G.IsBicolored 1 1 v ∧ G.IsBicolored 1 1 (reversePath v)

theorem reverse_false_one_color {G : KahlerGraph V} {n : ℕ} {v : Fin (n + 1) → V} :
    (G.IsBicolored n 0 v → G.IsBicolored n 0 (reversePath v)) ∧
      (G.IsBicolored 0 n v → G.IsBicolored 0 n (reversePath v))

def productGraph {W : Type*} (S : SimpleGraph V) (T : SimpleGraph W) : KahlerGraph (V × W) :=
  ⟨S □ ⊥, ⊥ □ T⟩

theorem reverse_not_bicolored_product {W : Type*} (S : SimpleGraph V) (T : SimpleGraph W)
    {p q n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {v : Fin (n + 1) → V × W}
    (h : (productGraph S T).IsBicolored p q v) (p' q' : ℕ) :
    ¬ (productGraph S T).IsBicolored p' q' (reversePath v)

theorem exists_bicolored : KahlerGraph.IsBicolored
    (productGraph (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))) 1 1
      ![(0, 0), (1, 0), (1, 1)]
```

## Lemma 9.1, the Cayley plane

`F₄/Spin(9)` is a 16-dimensional Riemannian symmetric space of rank 1.

```lean
-- CayleyPlane.lean
theorem plane_homeomorph (hp : IsPrimitive p) :
    ∃ Φ : (F4 ⧸ stF p) ≃ₜ {q : J // IsPrimitive q},
      ∀ g : F4, (Φ (QuotientGroup.mk g) : J) = g p

theorem plane_symmetry (hp : IsPrimitive p) : ∃ s : F4, s p = p ∧ (∀ x, s (s x) = x) ∧
    (∀ u ∈ Jh p, s u = -u) ∧ (∀ u, u ∈ Jh p ↔ ∃ D : DerJ, D.1 p = u) ∧
    ∀ D : DerJ, ((∀ x, s (D.1 (s x)) = D.1 x) ↔ D ∈ derStab p) ∧
      ((∀ x, s (D.1 (s x)) = -D.1 x) ↔ D ∈ derHalf p)

lemma inner_lie_half (hp : IsPrimitive p) (hz : z ∈ Jh p) (hw : w ∈ Jh p) :
    ⟪(⁅brD p z, brD p w⁆ : DerJ).1 z, w⟫ = (⟪z * z, w * w⟫ - ⟪z * w, z * w⟫) / 4

theorem plane_rank_one (hp : IsPrimitive p) (𝔞 : Submodule ℝ DerJ) (h𝔞 : 𝔞 ≤ derHalf p)
    (h : ∀ D ∈ 𝔞, ∀ E ∈ 𝔞, ⁅D, E⁆ = 0) : finrank ℝ 𝔞 ≤ 1
```

## Lemma 9.1, the smaller planes

`ℙ²(𝕂)` for `𝕂 = ℝ, ℂ, ℍ` embeds totally geodesically in `ℙ²(𝕆)`.

```lean
-- CayleyTower.lean
noncomputable def subalg : Fin 4 → Submodule ℝ Oct :=
  ![Submodule.span ℝ {1}, Alg.sub .C, Alg.sub .H, ⊤]

theorem subalg_closed (i : Fin 4) : 1 ∈ subalg i ∧
    (∀ x ∈ subalg i, ∀ y ∈ subalg i, x * y ∈ subalg i) ∧ ∀ x ∈ subalg i, star x ∈ subalg i

theorem subalg_mono : subalg 0 ≤ subalg 1 ∧ subalg 1 ≤ subalg 2 ∧ subalg 2 ≤ subalg 3

theorem finrank_subalg (i : Fin 4) : finrank ℝ (subalg i) = ![1, 2, 4, 8] i

noncomputable def hermIn (S : Submodule ℝ Oct) : Submodule ℝ J where
  carrier := {x | ∀ k, x.en k ∈ S}
  zero_mem' k := by rw [en_zero]; exact S.zero_mem
  add_mem' hx hy k := by rw [J.en_add]; exact S.add_mem (hx k) (hy k)
  smul_mem' r x hx k := by rw [J.en_smul]; exact S.smul_mem r (hx k)

def planeK (i : Fin 4) : Set J := {p | IsPrimitive p ∧ p ∈ hermIn (subalg i)}

noncomputable def geo (p z : J) (t : ℝ) : J := expF (t • (-4 : ℝ) • brD p z) p

theorem tangent_planeK (i : Fin 4) {c : ℝ → J} (hc : ∀ s, c s ∈ planeK i)
    (h : HasDerivAt c z 0) : z ∈ Jh (c 0) ∧ z ∈ hermIn (subalg i)

theorem totally_geodesic (i : Fin 4) (hp : p ∈ planeK i) (hz : z ∈ Jh p)
    (hz' : z ∈ hermIn (subalg i)) :
    geo p z 0 = p ∧ HasDerivAt (geo p z) z 0 ∧ ∀ t, geo p z t ∈ planeK i
```
