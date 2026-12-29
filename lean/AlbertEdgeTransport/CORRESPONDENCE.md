# Exactly Three Channels Generate F₄-Equivariant Pair Transport, and Invariant Scores Cannot See Its Rotation: An Attention Layer on the Albert Algebra: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is in [`albert-edge-transport`](https://github.com/johnzfitch/albert-edge-transport). `README.md` in this
folder says where the two differ.

Lines that begin with `-- assumes` are not in the source at that place. They name the hypotheses that the file
declares earlier with `variable` and that Lean adds to the statement.

## Section 4.3 and Section 6, tools: the logarithm near the unit and jets

The formal results speak of logarithms near the unit and of expansions in two parameters. `logOne` is the local inverse of `exp` at `0` in a complete normed real algebra; `Exp2 f a` says `f ε = 1 + ε² a + O(ε⁴)`; `Jet11 f c w` says `f(s, t) = c + s t w + O(‖(s, t)‖³)`. `mix f` (in `AlbertPairChannels`) is the mixed derivative `∂_s ∂_t f` at the origin.

```lean
-- Calculus.lean
-- assumes [CompleteSpace 𝔸]
noncomputable def logOne : 𝔸 → 𝔸 :=
  (hasStrictFDerivAt_exp_equiv (𝔸 := 𝔸)).localInverse exp _ 0

-- assumes [CompleteSpace 𝔸]
lemma exp_logOne : ∀ᶠ h in 𝓝 (1 : 𝔸), exp (logOne h) = h

-- assumes [CompleteSpace 𝔸]
lemma logOne_exp : ∀ᶠ m in 𝓝 (0 : 𝔸), logOne (exp m) = m

def Exp2 (f : ℝ → 𝔸) (a : 𝔸) : Prop :=
  (fun ε : ℝ => f ε - 1 - (ε ^ 2) • a) =O[𝓝 0] fun ε => ε ^ 4

theorem exp2_iff_logOne [CompleteSpace 𝔸] {f : ℝ → 𝔸} (hf : Tendsto f (𝓝 0) (𝓝 1)) (a : 𝔸) :
    (fun ε : ℝ => logOne (f ε) - (ε ^ 2) • a) =O[𝓝 0] (fun ε => ε ^ 4) ↔ Exp2 f a

def Jet11 (f : ℝ × ℝ → W) (c w : W) : Prop :=
  (fun p => f p - c - (p.1 * p.2) • w) =O[𝓝 0] fun p => ‖p‖ ^ 3

-- assumes [CompleteSpace W]
theorem jet_of_axes {f : ℝ × ℝ → W} (hf : AnalyticAt ℝ f 0) {c : W}
    (h1 : ∀ᶠ s in 𝓝 (0 : ℝ), f (s, 0) = c) (h2 : ∀ᶠ t in 𝓝 (0 : ℝ), f (0, t) = c) :
    Jet11 f c (mix f)
```

## Section 2.2, the sentence after Theorem 2.5

An operator outside `±Str₊(J)` may still fix `e` and preserve the trace form. The example is `1` on `ℝe` and `-1` on `V`.

```lean
-- PairTransport.lean
def InStrP (A : J →L[ℝ] J) : Prop := ∃ g ∈ StrP, toC g.toLinearMap = A
```

```lean
-- OffGeneric.lean
theorem outside_structure_group : ∃ A : J →L[ℝ] J, A 1 = 1 ∧ (∀ x y, ⟪A x, A y⟫ = ⟪x, y⟫) ∧
    ¬ InStrP A ∧ ¬ InStrP (-A)
```

## Proposition 4.11 (Leading compact curvature on the Albert carrier)

For `T_ε(x, y) = 𝒰(exp_J εx, exp_J εy)`, `x, y ∈ V`, the role-complete loop satisfies `Log H = ½ ε² β(W) + O(ε⁴)` with `W = (x_i - x_j) ∧ (y_j - y_k)`. The leading coefficient depends only on the `52` part of `W`; the kernel of `β` on `Λ²V` is `273`. The class score is `½ ‖I - H‖² = ⅛ ε⁴ ‖β(W)‖² + O(ε⁶)`.

```lean
-- RoleLeading.lean
noncomputable def frobSq (A : Module.End ℝ J) : ℝ := LinearMap.trace ℝ J (adjoint A * A)

noncomputable def roleLoop (xi xj yj yk : V) (ε : ℝ) : F4 :=
  let T : V → V → F4 := fun x y => Uc (expJ (ε • (x : J))) (expJ (ε • (y : J)))
  T xi yj * (T xj yj)⁻¹ * T xj yk * (T xi yk)⁻¹

theorem quartic_score {H : ℝ → J →L[ℝ] J} {Z : J →L[ℝ] J} (hH : Exp2 H Z) :
    (fun ε : ℝ => frobSq (1 - H ε).toLinearMap - ε ^ 4 * frobSq Z.toLinearMap) =O[𝓝 0]
      fun ε => ε ^ 6

theorem albert_role_leading {B : Set (J →L[ℝ] J)} (hB : IsLogChart B) (xi xj yj yk : V)
    {W : V ⊗[ℝ] V} (hW : W = (1 / 2 : ℝ) • ((xi - xj) ⊗ₜ (yj - yk) - (yj - yk) ⊗ₜ (xi - xj))) :
    ((brT W : Module.End ℝ J) = br ((xi - xj : V) : J) ((yj - yk : V) : J)) ∧
    (∀ᶠ ε in 𝓝 (0 : ℝ), ∃ Z ∈ B, exp Z = F4.toCLM (roleLoop xi xj yj yk ε)) ∧
    ((fun ε : ℝ => logF B (roleLoop xi xj yj yk ε) - (1 / 2 * ε ^ 2) • toC (brT W).1) =O[𝓝 0]
      fun ε => ε ^ 4) ∧
    (W = Pr 2 W + Pr 3 W ∧ brT W = brT (Pr 2 W) ∧ brT (Pr 3 W) = 0 ∧
      (R 3).toSubmodule = Alt2V ⊓ LinearMap.ker brT) ∧
    (fun ε : ℝ => 1 / 2 * frobSq (1 - (roleLoop xi xj yj yk ε).1.toLinearMap) -
      1 / 8 * ε ^ 4 * frobSq (brT W).1) =O[𝓝 0] fun ε => ε ^ 6
```

## Proposition 4.12 (A symmetric second moment has no skew content)

`M = Σ_j α_j Π_V κ_j ⊗ Π_V κ_j` is symmetric and `Π₅₂ M = Π₂₇₃ M = 0`.

```lean
-- Selection.lean
theorem symmetric_moment (S : Finset κ) (α : κ → ℝ) (k : κ → J) :
    let M : V ⊗[ℝ] V := ∑ j ∈ S, α j • (pi0 (k j) ⊗ₜ[ℝ] pi0 (k j))
    swapT M = M ∧ Pi52 M = 0 ∧ Pi273 M = 0
```

## Definition 5.1

A defect interface `(∂, D, Q)` on `W` with `∂ Q = I`; the projection `Π_ker = I - Q ∂` onto `ker ∂` along `im Q`; the state `y` is closed with target `σ` if `∂ y = σ`. The two interfaces of the paper are the strict one, `D = E_off`, and that of one Peirce view, `D = S_a`.

```lean
-- Defect.lean
structure DefectInterface (K W D : Type*) [CommRing K] [AddCommGroup W] [Module K W]
    [AddCommGroup D] [Module K D] where
  /-- the defect map -/
  d : W →ₗ[K] D
  /-- the chosen right inverse -/
  Q : D →ₗ[K] W
  /-- `d Q = I_D` -/
  dQ : d ∘ₗ Q = LinearMap.id

def DefectInterface.proj : W →ₗ[K] W := LinearMap.id - S.Q ∘ₗ S.d

theorem DefectInterface.proj_isProj : S.proj ∘ₗ S.proj = S.proj ∧ range S.proj = ker S.d ∧
    ker S.proj = range S.Q

def DefectInterface.IsClosedAt (y : W) (σ : D) : Prop := S.d y = σ

def DefectInterface.close (σ : D) (p : W) : W := S.Q σ + S.proj p
```

```lean
-- Peirce.lean
-- assumes he : IsFrame e
noncomputable def viewProj (a : Fin 3) : J →ₗ[ℝ] Jh (e a) :=
  (peirceHalf (e a)).codRestrict (Jh (e a)) (half_mem (he.idem a))

-- assumes he : IsFrame e
noncomputable def offProj : J →ₗ[ℝ] Eoff e :=
  (LinearMap.id - ∑ a, peirce1 (e a)).codRestrict (Eoff e) fun x => by
    obtain ⟨g, hg⟩ := frame_conj he
    rw [mem_Eoff_iff hg]
    intro k
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply, F4.map_sub,
      F4.map_sum, map_peirce1 hg, J.dg_sub, dg_sum, J.dg_smul, dg_E]
    simp

-- assumes he : IsFrame e
noncomputable def peirceInterface (a : Fin 3) : DefectInterface ℝ J (Jh (e a)) where
  d := viewProj he a
  Q := (Jh (e a)).subtype
  dQ := LinearMap.ext fun x => Subtype.ext (half_of_mem (he.idem a) x.2)

-- assumes he : IsFrame e
noncomputable def strictInterface : DefectInterface ℝ J (Eoff e) where
  d := offProj he
  Q := (Eoff e).subtype
  dQ := LinearMap.ext fun x => Subtype.ext (by
    simp [coe_offProj, mem_Eoff.mp x.2])
```

## Proposition 5.2 (Defect closure)

`y = Q σ + Π_ker p` satisfies `∂ y = σ` for all `σ, p`; every state is of this form; `y = p + Q (σ - ∂ p)`; and `y = p` exactly when `σ = ∂ p`.

```lean
-- Defect.lean
theorem DefectInterface.closure :
    (∀ σ p, S.IsClosedAt (S.close σ p) σ) ∧ (∀ y, ∃ σ p, S.close σ p = y) ∧
      (∀ σ p, S.close σ p = p + S.Q (σ - S.d p)) ∧ ∀ σ p, S.close σ p = p ↔ σ = S.d p
```

## Proposition 5.3 (Closure naturality)

(1) For a fixed interface, `∂ (T y) = σ` for all closed states `y` with target `σ` if and only if `∂ T = ∂`, equivalently `∂ T Q = I` and `T (ker ∂) ⊆ ker ∂`. (2) If `∂_i T = R ∂_j`, then `∂_j y = σ` implies `∂_i (T y) = R σ`.

```lean
-- Defect.lean
theorem DefectInterface.fixed_interface (T : W →ₗ[K] W) :
    ((∀ σ p, S.d (T (S.close σ p)) = σ) ↔ S.d ∘ₗ T = S.d) ∧
      (S.d ∘ₗ T = S.d ↔ S.d ∘ₗ T ∘ₗ S.Q = LinearMap.id ∧ ∀ x ∈ ker S.d, T x ∈ ker S.d)

theorem transported_certificate {di : Wi →ₗ[K] Di} {dj : Wj →ₗ[K] Dj} {T : Wj →ₗ[K] Wi}
    {R : Dj →ₗ[K] Di} (h : di ∘ₗ T = R ∘ₗ dj) {y : Wj} {σ : Dj} (hy : dj y = σ) :
    di (T y) = R σ
```

## Lemma 5.4 (When a transported interface exists)

For `∂_j` onto, a linear `R` with `∂_i T = R ∂_j` exists if and only if `∂_i T (ker ∂_j) = 0`; it is unique, and `R = ∂_i T Q_j` for every right inverse `Q_j`.

```lean
-- Defect.lean
theorem transported_interface {dj : Wj →ₗ[K] Dj} (hj : Function.Surjective dj)
    (di : Wi →ₗ[K] Di) (T : Wj →ₗ[K] Wi) :
    ((∃ R : Dj →ₗ[K] Di, di ∘ₗ T = R ∘ₗ dj) ↔ ∀ x ∈ ker dj, di (T x) = 0) ∧
      (∀ R R' : Dj →ₗ[K] Di, di ∘ₗ T = R ∘ₗ dj → di ∘ₗ T = R' ∘ₗ dj → R = R') ∧
      ∀ R : Dj →ₗ[K] Di, di ∘ₗ T = R ∘ₗ dj →
        ∀ Q : Dj →ₗ[K] Wj, dj ∘ₗ Q = LinearMap.id → R = di ∘ₗ T ∘ₗ Q
```

## Proposition 5.7 (Peirce compatibility is an exact sequence)

`0 → E_off → S₁ ⊕ S₂ ⊕ S₃ → E_off → 0` with `Ψ(r) = (π_a r)_a` and the mismatch map is exact, of the dimensions 24, 48, 24. `dim ker Π_a^{1/2} = 11`; the three kernels meet in the span of the frame, of dimension 3; and `dim ker π_{E_off} = 3`.

```lean
-- Peirce.lean
-- assumes he : IsFrame e
noncomputable def Psi : Eoff e →ₗ[ℝ] ∀ a, Jh (e a) :=
  LinearMap.pi fun a => viewProj he a ∘ₗ (Eoff e).subtype

-- assumes he : IsFrame e
noncomputable def mismatch : (∀ a, Jh (e a)) →ₗ[ℝ] Eoff e :=
  ∑ a, (((peirceHalf (e (a + 1)) ∘ₗ (Jh (e a)).subtype).codRestrict (Eoff e)
      (Jh_le_Eoff he a (a + 1))) ∘ₗ LinearMap.proj a -
    ((peirceHalf (e a) ∘ₗ (Jh (e (a + 1))).subtype).codRestrict (Eoff e)
      (Jh_le_Eoff he (a + 1) a)) ∘ₗ LinearMap.proj (a + 1))

-- assumes he : IsFrame e
lemma coe_mismatch (s : ∀ a, Jh (e a)) : (mismatch he s : J) =
    ∑ a, (peirceHalf (e (a + 1)) (s a : J) - peirceHalf (e a) (s (a + 1) : J))

-- assumes he : IsFrame e
theorem peirce_compatibility :
    (Function.Injective (Psi he) ∧ Function.Surjective (mismatch he) ∧
      LinearMap.range (Psi he) = LinearMap.ker (mismatch he)) ∧
    (Module.finrank ℝ (Eoff e) = 24 ∧ Module.finrank ℝ (∀ a, Jh (e a)) = 48) ∧
    (∀ a, Module.finrank ℝ (LinearMap.ker (viewProj he a)) = 11) ∧
    (⨅ a, LinearMap.ker (viewProj he a) = Submodule.span ℝ (Set.range e) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range e)) = 3) ∧
    LinearMap.ker (offProj he) = Submodule.span ℝ (Set.range e) ∧
      Module.finrank ℝ (LinearMap.ker (offProj he)) = 3
```

## Equation (6.1): the canonical fixed-frame block

The forward map: the encoder fields, the gates, the default score of Section 6.5, the weights, the aggregate `K_i`, the context gauge `G_i = e^{g_δ δ_i} P(S̃_i^{g_s/2}) exp(g_u Log 𝒰_i)`, the edge `B_ij = Γ^jet(u_i ⊗ v_j) Ô(q_i, κ_j) r_ij`, the gauged edge `E_ij = G_i B_ij G_j⁻¹`, the payload of the triangle branch, and the gated closure. `canonical_block` writes the map out for `r_ij = I`.

```lean
-- BlockParts.lean
noncomputable def ctxDil (q K : J) : ℝ := 1 / 3 * (Real.log (nrm q) + Real.log (nrm K))

noncomputable def ctxS (q K : J) : J := Real.exp (-ctxDil q K) • P (sqrtJ q) K

noncomputable def powJ (x : J) (r : ℝ) : J := expJ (r • logJ x)

theorem powJ_props {x : J} (hx : x ∈ Om) :
    powJ x 1 = x ∧ powJ x (1 / 2) = sqrtJ x ∧ powJ x (-1) = invJ x ∧ powJ x 0 = 1

noncomputable def ctxG (B : Set (J →L[ℝ] J)) (gδ gs gu : ℝ) (q K : J) : J →L[ℝ] J :=
  Real.exp (gδ * ctxDil q K) • (toC (P (powJ (ctxS q K) (gs / 2))) * exp (gu • logF B (Uc q K)))

noncomputable def ctxE (B : Set (J →L[ℝ] J)) (gδ gs gu : ℝ) (q K : J) : J ≃ₗ[ℝ] J :=
  have h1 : exp (gu • logF B (Uc q K)) * exp (-(gu • logF B (Uc q K))) = 1 := (expU _).3
  have h2 : exp (-(gu • logF B (Uc q K))) * exp (gu • logF B (Uc q K)) = 1 := (expU _).4
  have e0 : (0 : ℝ) < Real.exp (gδ * ctxDil q K) := Real.exp_pos _
  have h3 : toC (P (powJ (ctxS q K) (gs / 2))) * toC (P (powJ (ctxS q K) (-(gs / 2)))) = 1 := by
    rw [powJ, powJ, P_expJ, P_expJ, neg_smul, map_neg, map_neg, smul_neg]
    exact (expU _).3
  have h4 : toC (P (powJ (ctxS q K) (-(gs / 2)))) * toC (P (powJ (ctxS q K) (gs / 2))) = 1 := by
    rw [powJ, powJ, P_expJ, P_expJ, neg_smul, map_neg, map_neg, smul_neg]
    exact (expU _).4
  LinearEquiv.ofLinearMap (ctxG B gδ gs gu q K).toLinearMap
    ((Real.exp (gδ * ctxDil q K))⁻¹ • (exp (-(gu • logF B (Uc q K))) *
      toC (P (powJ (ctxS q K) (-(gs / 2)))))).toLinearMap
    (LinearMap.ext fun x => by
      refine DFunLike.congr_fun (f := ctxG B gδ gs gu q K * _) (g := 1) ?_ x
      rw [ctxG, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ e0.ne', one_smul,
        mul_assoc, ← mul_assoc (exp (gu • _)), h1, one_mul, h3])
    (LinearMap.ext fun x => by
      refine DFunLike.congr_fun (f := _ * ctxG B gδ gs gu q K) (g := 1) ?_ x
      rw [ctxG, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ e0.ne', one_smul,
        mul_assoc, ← mul_assoc (toC _) (toC _), h4, one_mul, h2])

-- assumes hB : IsLogChart B
theorem ctxE_mem (gδ gs gu : ℝ) (q K : J) : ctxE B gδ gs gu q K ∈ StrP

noncomputable def relEig (q κ : J) : List ℝ := (relSpec q κ).sort (· ≥ ·)

noncomputable def score (a1 a2 a31 a32 a4 τ : ℝ) (u v : V) (q κ : J) : ℝ :=
  a1 * (⟪u, v⟫ / τ) + a2 * dN (u : J) u v +
    a31 * Real.log ((relEig q κ).getD 0 0 / (relEig q κ).getD 1 0) +
    a32 * Real.log ((relEig q κ).getD 1 0 / (relEig q κ).getD 2 0) +
    a4 * frobSq (LinearMap.id - (Uc q κ).1.toLinearMap)
```

```lean
-- Block.lean
structure Gates where
  /-- the gate of the dilation channel of the pair transport -/
  c1 : ℝ
  /-- the gate of the shape channel -/
  c26 : ℝ
  /-- the gate of the rotation channel -/
  c52 : ℝ
  /-- the gate of the skew off-structure channel -/
  γ₂₇₃ : ℝ
  /-- the gate of the symmetric off-structure channel -/
  γ₃₂₄ : ℝ
  /-- the dilation gate of the context gauge -/
  gδ : ℝ
  /-- the shape gate of the context gauge -/
  gs : ℝ
  /-- the rotation gate of the context gauge -/
  gu : ℝ
  /-- the coefficient of the bilinear score -/
  a1 : ℝ
  /-- the coefficient of the cubic score -/
  a2 : ℝ
  /-- the first coefficient of the spectral score -/
  a31 : ℝ
  /-- the second coefficient of the spectral score -/
  a32 : ℝ
  /-- the coefficient of the class term -/
  a4 : ℝ
  /-- the score temperature -/
  τ : ℝ
  /-- the closure gate -/
  gd : ℝ
  /-- the gate of the data probe of the triangle branch -/
  gρ : ℝ
  /-- the gate of the learned probe of the triangle branch -/
  gF : ℝ

structure Fields (ι D : Type*) where
  /-- the receiver field -/
  hQ : ι → J
  /-- the source field -/
  hK : ι → J
  /-- the payload -/
  w : ι → J
  /-- the defect target -/
  σ : ι → D
  /-- the transported payload field of the triangle branch -/
  pdata : ι → J
  /-- the learned probe field of the triangle branch -/
  plearned : ι → J

structure Routing (ι : Type*) where
  /-- the candidate set of a receiver -/
  S : ι → Finset ι
  /-- the routed pairs `(j, k)` of a receiver -/
  T : ι → Finset (ι × ι)
  /-- the weights of the triples -/
  ν : ι → ι → ι → ℝ

noncomputable def Fields.u (i : ι) : V := pi0 (F.hQ i)

noncomputable def Fields.q (i : ι) : J := expJ (F.hQ i)

noncomputable def Fields.v (i j : ι) : V := F4.onV (r i j) (pi0 (F.hK j))

noncomputable def Fields.κ (i j : ι) : J := r i j (expJ (F.hK j))

noncomputable def Fields.s (i j : ι) : ℝ :=
  score g.a1 g.a2 g.a31 g.a32 g.a4 g.τ (F.u i) (F.v r i j) (F.q i) (F.κ r i j)

noncomputable def Fields.α (i j : ι) : ℝ := softmax (R.S i) (F.s g r i) j

noncomputable def Fields.K (i : ι) : J := ∑ j ∈ R.S i, F.α g R r i j • F.κ r i j

noncomputable def Fields.G (i : ι) : J ≃ₗ[ℝ] J := ctxE B g.gδ g.gs g.gu (F.q i) (F.K g R r i)

noncomputable def Fields.edgeC (i j : ι) : J →L[ℝ] J :=
  GamJet g.c1 g.c26 g.c52 (F.u i ⊗ₜ F.v r i j) * Ohat g.γ₂₇₃ g.γ₃₂₄ (F.q i) (F.κ r i j) *
    F4.toCLM (r i j)

noncomputable def Fields.edge (i j : ι) : J →ₗ[ℝ] J := (F.edgeC g r i j).toLinearMap

noncomputable def Fields.E (i j : ι) : J →ₗ[ℝ] J := gaugedEdge (F.edge g r) (F.G B g R r) i j

noncomputable def Fields.curv (i j k : ι) : J →ₗ[ℝ] J :=
  F.E B g R r i k - F.E B g R r i j ∘ₗ F.E B g R r j k

noncomputable def Fields.wtri (i : ι) : J := ∑ t ∈ R.T i, R.ν i t.1 t.2 •
  F.curv B g R r i t.1 t.2 (g.gρ • F.pdata t.2 + g.gF • F.plearned t.2)

noncomputable def Fields.agg (i : ι) : J :=
  ∑ j ∈ R.S i, F.α g R r i j • F.E B g R r i j (F.w j) + F.wtri B g R r i

noncomputable def Fields.target (i : ι) : D :=
  ∑ j ∈ R.S i, F.α g R r i j • S₀.d (r i j (S₀.Q (F.σ j))) +
    (S₀.gauge (F.G B g R r i)).d (F.wtri B g R r i)

noncomputable def Fields.out (i : ι) : J :=
  (S₀.gauge (F.G B g R r i)).gate g.gd (F.target B S₀ g R r i) (F.agg B g R r i)

theorem canonical_block (i : ι) :
    let α := F.α g R 1
    let G := F.G B g R 1
    let E : ι → ι → J → J := fun i j x => G i (GamJet g.c1 g.c26 g.c52
      (pi0 (F.hQ i) ⊗ₜ pi0 (F.hK j)) (Ohat g.γ₂₇₃ g.γ₃₂₄ (expJ (F.hQ i)) (expJ (F.hK j))
        ((G j).symm x)))
    let wtri := ∑ t ∈ R.T i, R.ν i t.1 t.2 •
      (E i t.2 (g.gρ • F.pdata t.2 + g.gF • F.plearned t.2) -
        E i t.1 (E t.1 t.2 (g.gρ • F.pdata t.2 + g.gF • F.plearned t.2)))
    let yt := ∑ j ∈ R.S i, α i j • E i j (F.w j) + wtri
    let σ := ∑ j ∈ R.S i, α i j • F.σ j + S₀.d ((G i).symm wtri)
    (∀ i j, α i j = softmax (R.S i) (fun j => score g.a1 g.a2 g.a31 g.a32 g.a4 g.τ
      (pi0 (F.hQ i)) (pi0 (F.hK j)) (expJ (F.hQ i)) (expJ (F.hK j))) j) ∧
    (∀ i x, G i x = ctxG B g.gδ g.gs g.gu (expJ (F.hQ i))
      (∑ j ∈ R.S i, α i j • expJ (F.hK j)) x) ∧
    F.out B S₀ g R 1 i = yt + g.gd • G i (S₀.Q (σ - S₀.d ((G i).symm yt)))
```

## Corollary 6.1 (Invariant scalar scores do not determine the operator registers)

The trivial channel contains the bilinear score. A diagonal-invariant function factors through the orbits. There are pairs `(q, K)` and `(q, K')` on which all diagonal invariants and all class functions of the compact factor agree, while the compact factors differ.

```lean
-- Registers.lean
theorem trivial_channel (u v : V) : Pr 0 (u ⊗ₜ v) = (⟪u, v⟫ / √26) • delta

theorem invariants_do_not_determine :
    (∀ {α : Type v} (f : J × J → α), (∀ (h : F4) x y, f (h x, h y) = f (x, y)) →
      ∀ p p' : J × J, (∃ h : F4, p' = (h p.1, h p.2)) → f p' = f p) ∧
    ∃ q ∈ Om, ∃ K ∈ Om, ∃ K' ∈ Om,
      (∀ {α : Type v} (f : J → J → α), (∀ (h : F4) x y, f (h x) (h y) = f x y) →
        f q K' = f q K) ∧
      (∀ {α : Type w} (χ : F4 → α), (∀ h u : F4, χ (h * u * h⁻¹) = χ u) →
        χ (Uc q K') = χ (Uc q K)) ∧
      IsConj (Uc q K) (Uc q K') ∧ Uc q K' ≠ Uc q K ∧
      P (sqrtJ q) * P (sqrtJ K') ≠ P (sqrtJ q) * P (sqrtJ K)
```

## Proposition 6.3 (The shared-square lane covers a proper subset of `{q ⪰ εe}`)

With `r_ℓ ∈ E_off` the diagonal of `ε e + Σ r_ℓ ∘ r_ℓ` is `(ε + a₁₂ + a₃₁, ε + a₁₂ + a₂₃, ε + a₂₃ + a₃₁)`, so `d₁ + d₂ - d₃ = ε + 2 a₁₂ ≥ ε` and cyclically. `diag(100, 1, 1)` is not reached; the image lies in `{q ⪰ ε e}`, properly, by `diag(M, ε, ε)` for `M > ε`.

```lean
-- Peirce.lean
def PosSemi (x : J) : Prop := ∀ y : J, 0 ≤ ⟪x * y, y⟫

theorem posSemi_iff {x : J} : PosSemi x ↔ x ∈ closure Om

noncomputable def edgeProj (e : Fin 3 → J) (k : Fin 3) : J →ₗ[ℝ] J :=
  peirceHalf (e (k + 1)) ∘ₗ peirceHalf (e (k + 2))

noncomputable def edgeEnergy {ℓ : Type*} [Fintype ℓ] (e : Fin 3 → J) (r : ℓ → J) (k : Fin 3) : ℝ :=
  ∑ l, ⟪edgeProj e k (r l), edgeProj e k (r l)⟫ / 2

noncomputable def lane {ℓ : Type*} [Fintype ℓ] (ε : ℝ) (r : ℓ → J) : J :=
  ε • (1 : J) + ∑ l, r l * r l

-- assumes he : IsFrame e
theorem lane_diagonal {ℓ : Type*} [Fintype ℓ] (ε : ℝ) (r : ℓ → J) (hr : ∀ l, r l ∈ Eoff e) :
    (∀ i, ⟪lane ε r, e i⟫ = ε + edgeEnergy e r (i + 1) + edgeEnergy e r (i + 2)) ∧
      (∀ k, ⟪lane ε r, e (k + 1)⟫ + ⟪lane ε r, e (k + 2)⟫ - ⟪lane ε r, e k⟫ =
        ε + 2 * edgeEnergy e r k) ∧
      (∀ k, 0 ≤ edgeEnergy e r k) ∧ PosSemi (lane ε r - ε • (1 : J))

-- assumes he : IsFrame e
theorem lane_proper {ℓ : Type*} [Fintype ℓ] (ε : ℝ) :
    (0 ≤ ε → ∀ r : ℓ → J, (∀ l, r l ∈ Eoff e) → lane ε r ≠ (100 : ℝ) • e 0 + e 1 + e 2) ∧
      (∀ M, ε < M → PosSemi (M • e 0 + ε • e 1 + ε • e 2 - ε • (1 : J)) ∧
        ∀ r : ℓ → J, (∀ l, r l ∈ Eoff e) → lane ε r ≠ M • e 0 + ε • e 1 + ε • e 2) ∧
      lane ε '' {r : ℓ → J | ∀ l, r l ∈ Eoff e} ⊂ {q | PosSemi (q - ε • (1 : J))}
```

## Proposition 6.5 (Equivariance of normalized selection)

For an invariant score and candidate sets that move with the permutation, the weights are invariant under the group and equivariant under relabeling. For softmax the weights are positive with sum one, so `K_i = Σ α_ij κ_j ∈ Ω`. The conditions on a permutation are asked of that one permutation.

```lean
-- Selection.lean
structure Normalization (κ : Type*) where
  /-- the weights on `S` obtained from the scores -/
  N : Finset κ → (κ → ℝ) → κ → ℝ
  /-- scores outside `S` play no role -/
  congr : ∀ S s s', (∀ j ∈ S, s j = s' j) → N S s = N S s'
  /-- the weights are nonnegative -/
  nonneg : ∀ S s j, 0 ≤ N S s j
  /-- the weights vanish outside `S` -/
  outside : ∀ S s j, j ∉ S → N S s j = 0
  /-- the weights sum to one -/
  sum_one : ∀ S s, S.Nonempty → ∑ j ∈ S, N S s j = 1
  /-- relabeling the candidates relabels the weights -/
  relabel : ∀ (π : Equiv.Perm κ) S s j,
    N (S.map π.toEmbedding) (fun k => s (π.symm k)) (π j) = N S s j

noncomputable def softmax (S : Finset κ) (s : κ → ℝ) (j : κ) : ℝ :=
  haveI := Classical.dec (j ∈ S)
  if j ∈ S then Real.exp (s j) / ∑ k ∈ S, Real.exp (s k) else 0

noncomputable def softmaxN (κ : Type*) : Normalization κ where
  N := softmax
  congr _ _ _ h := softmax_congr h
  nonneg S s j := by
    by_cases hj : j ∈ S
    · exact (softmax_pos s hj).le
    · rw [softmax_of_notMem s hj]
  outside _ s _ h := softmax_of_notMem s h
  sum_one _ s hS := softmax_sum hS s
  relabel := softmax_relabel

theorem aggregate_mem_Om {S : Finset κ} (hS : S.Nonempty) {α : κ → ℝ} (hα : ∀ j ∈ S, 0 < α j)
    {k : κ → J} (hk : ∀ j ∈ S, k j ∈ Om) : ∑ j ∈ S, α j • k j ∈ Om

theorem normalized_selection {G X ι : Type*} [Group G] [MulAction G X]
    [MulAction (Equiv.Perm ι) X] (s : X → ι → ι → ℝ) (S : ι → Finset ι)
    (hG : ∀ (g : G) x i j, s (g • x) i j = s x i j) :
    (∀ (𝒩 : Normalization ι) (g : G) x i j, 𝒩.N (S i) (s (g • x) i) j = 𝒩.N (S i) (s x i) j) ∧
      (∀ π : Equiv.Perm ι, (∀ x i j, s (π • x) (π i) (π j) = s x i j) →
        (∀ i, S (π i) = (S i).map π.toEmbedding) → ∀ (𝒩 : Normalization ι) x i j,
          𝒩.N (S (π i)) (s (π • x) (π i)) (π j) = 𝒩.N (S i) (s x i) j) ∧
      ∀ x i, (S i).Nonempty →
        (∀ j ∈ S i, 0 < softmax (S i) (s x i) j) ∧ ∑ j ∈ S i, softmax (S i) (s x i) j = 1 ∧
          ∀ k : ι → J, (∀ j ∈ S i, k j ∈ Om) → ∑ j ∈ S i, softmax (S i) (s x i) j • k j ∈ Om
```

## Proposition 6.6 (Context-normalized invariant gates)

`Y_i = Σ_{j,R} α_ij f_R(I_ij, A_i) M_{R,ij}` is equivariant under the group and under permutations of the sources. The conditions on a permutation are asked of that one permutation.

```lean
-- Selection.lean
noncomputable def gatedOutput (φ : Dat → A) (ψ : Dat → A → ℝ) (f : ρ → Dat → A → ℝ) (S : Finset κ)
    (I : κ → Dat) (m : ρ → κ → M) : M :=
  ∑ j ∈ S, ∑ R, (softmax S (fun j => ψ (I j) (∑ k ∈ S, φ (I k))) j *
    f R (I j) (∑ k ∈ S, φ (I k))) • m R j

theorem context_gates {G X ι : Type*} [Group G] [MulAction G X] [MulAction (Equiv.Perm ι) X]
    [DistribMulAction G M] [SMulCommClass G ℝ M] (φ : Dat → A) (ψ : Dat → A → ℝ)
    (f : ρ → Dat → A → ℝ) (S : ι → Finset ι) (I : X → ι → ι → Dat) (m : X → ρ → ι → ι → M)
    (hI : ∀ (g : G) x i j, I (g • x) i j = I x i j)
    (hm : ∀ (g : G) x R i j, m (g • x) R i j = g • m x R i j) :
    (∀ (g : G) x i, gatedOutput φ ψ f (S i) (I (g • x) i) (fun R => m (g • x) R i) =
        g • gatedOutput φ ψ f (S i) (I x i) fun R => m x R i) ∧
      (∀ (π : Equiv.Perm ι) x i, gatedOutput φ ψ f ((S i).map π.toEmbedding)
        (fun j => I x i (π.symm j)) (fun R j => m x R i (π.symm j)) =
          gatedOutput φ ψ f (S i) (I x i) fun R => m x R i) ∧
      ∀ π : Equiv.Perm ι, (∀ x i j, I (π • x) (π i) (π j) = I x i j) →
        (∀ x R i j, m (π • x) R (π i) (π j) = m x R i j) →
        (∀ i, S (π i) = (S i).map π.toEmbedding) → ∀ x i,
          gatedOutput φ ψ f (S (π i)) (I (π • x) (π i)) (fun R => m (π • x) R (π i)) =
            gatedOutput φ ψ f (S i) (I x i) fun R => m x R i
```

## Proposition 6.8 (The relative spectrum and the scale-free logit count)

For `λ = spec P(q^{-1/2}) κ` one has `λ(sq, tκ) = (t/s) λ(q, κ)` and `λ(κ, q) = λ(q, κ)⁻¹` up to order. So there are two scale-free logits on `J` and one on the rank-two face.

```lean
-- Residue.lean
noncomputable def specJ (x : J) : Multiset ℝ :=
  (Polynomial.X ^ 3 - Polynomial.C (tr x) * Polynomial.X ^ 2 + Polynomial.C (sig x) * Polynomial.X -
    Polynomial.C (nrm x)).roots

lemma specJ_of {x : J} {g : F4} {d : Fin 3 → ℝ} (h : g x = diag d) :
    specJ x = univ.val.map d

noncomputable def relSpec (q κ : J) : Multiset ℝ := specJ (P (invJ (sqrtJ q)) κ)

theorem relative_spectrum (hq : q ∈ Om) (hκ : κ ∈ Om) :
    (∃ l : Fin 3 → ℝ, (∀ i, 0 < l i) ∧ relSpec q κ = univ.val.map l ∧
      ∀ z : ℝ, nrm (κ - z • q) = nrm q * ∏ i, (l i - z)) ∧
    (∀ s t : ℝ, 0 < s → 0 < t → relSpec (s • q) (t • κ) = (relSpec q κ).map fun x => t / s * x) ∧
    relSpec κ q = (relSpec q κ).map (·⁻¹) ∧
    (∀ l : Fin 3 → ℝ, (∀ i, 0 < l i) → ∃ κ' ∈ Om, relSpec q κ' = univ.val.map l) ∧
    Module.finrank ℝ ((Fin 3 → ℝ) ⧸ Submodule.span ℝ {(1 : Fin 3 → ℝ)}) = 2

theorem relative_spectrum_face {c q κ : J} (hc : IsRankTwo c) (hq : PosIn (J1 c) q)
    (hκ : PosIn (J1 c) κ) :
    (∃ l : Fin 2 → ℝ, (∀ i, 0 < l i) ∧
      (∃ r, PosIn (J1 c) r ∧ P r q = c ∧ ∃ f : Fin 2 → J, IsPair (1 - c) f ∧
        P r κ = l 0 • f 0 + l 1 • f 1) ∧
      (∀ z : ℝ, sig (κ - z • q) = sig q * ((l 0 - z) * (l 1 - z))) ∧
      (∀ s t : ℝ, 0 < s → 0 < t → ∀ z : ℝ,
        sig (t • κ - z • s • q) = sig (s • q) * ((t / s * l 0 - z) * (t / s * l 1 - z))) ∧
      ∀ z : ℝ, sig (q - z • κ) = sig κ * (((l 0)⁻¹ - z) * ((l 1)⁻¹ - z))) ∧
    (∀ l : Fin 2 → ℝ, (∀ i, 0 < l i) → ∃ κ', PosIn (J1 c) κ' ∧
      ∀ z : ℝ, sig (κ' - z • q) = sig q * ((l 0 - z) * (l 1 - z))) ∧
    Module.finrank ℝ ((Fin 2 → ℝ) ⧸ Submodule.span ℝ {(1 : Fin 2 → ℝ)}) = 1
```

## Definition 6.12 and Proposition 6.13 (Algebraic properties of the interaction residue)

`Δ(q, k) = ½ (P(q^{1/2}) k + P(k^{1/2}) q) - q - k + e = a e + x`. `Δ` is symmetric, zero if one argument is `e`, and equivariant. Along `exp_J su`, `exp_J tv` the mixed derivatives of `Δ, a, x` are `u∘v`, `⅓ ⟨u, v⟩` and `u∘v - ⅓ ⟨u, v⟩ e = ½ Π_V (u × v)`.

```lean
-- Residue.lean
noncomputable def resid (q k : J) : J :=
  (1 / 2 : ℝ) • (P (sqrtJ q) k + P (sqrtJ k) q) - q - k + 1

noncomputable def residA (q k : J) : ℝ := 1 / 3 * tr (resid q k)

noncomputable def residX (q k : J) : V := pi0 (resid q k)

lemma resid_split (q k : J) : resid q k = residA q k • 1 + (residX q k : J)

theorem resid_properties :
    (∀ q k, resid q k = resid k q ∧ residA q k = residA k q ∧ residX q k = residX k q) ∧
    (∀ k ∈ Om, resid 1 k = 0 ∧ resid k 1 = 0 ∧ residA 1 k = 0 ∧ residA k 1 = 0 ∧
      residX 1 k = 0 ∧ residX k 1 = 0) ∧
    ∀ (g : F4) (q k : J), resid (g q) (g k) = g (resid q k) ∧ residA (g q) (g k) = residA q k ∧
      residX (g q) (g k) = F4.onV g (residX q k)

theorem resid_mixed (u v : V) :
    mix (fun p => resid (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J)))) = (u : J) * v ∧
    mix (fun p => residA (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J)))) = 1 / 3 * ⟪(u : J), v⟫ ∧
    mix (fun p => (residX (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J))) : J)) =
      (u : J) * v - (1 / 3 * ⟪(u : J), v⟫) • (1 : J) ∧
    (u : J) * v - (1 / 3 * ⟪(u : J), v⟫) • (1 : J) =
      (1 / 2 : ℝ) • (pi0 (cross (u : J) v) : J)
```

## Construction 6.14 (Polar-completed pair transport)

A lift `ξ` of the compact factor with (L) and (L₀), and `Γ_c(q, k) = exp(c₁/√78 a I) P(exp_J(c₂₆/(2√7) x)) exp(⅔ c₅₂ ξ)`. The logarithm of a chart is such a lift near `(e, e)`.

```lean
-- PairTransport.lean
def InStrP (A : J →L[ℝ] J) : Prop := ∃ g ∈ StrP, toC g.toLinearMap = A

structure IsLift (D : Set (J × J)) (ξ : J → J → J →L[ℝ] J) : Prop where
  cone : ∀ q k, (q, k) ∈ D → q ∈ Om ∧ k ∈ Om
  swap : ∀ q k, (q, k) ∈ D → (k, q) ∈ D
  map : ∀ (g : F4) q k, (q, k) ∈ D → (g q, g k) ∈ D
  der : ∀ q k, (q, k) ∈ D → ξ q k ∈ derC
  exp_eq : ∀ q k, (q, k) ∈ D → exp (ξ q k) = F4.toCLM (Uc q k)
  odd : ∀ q k, (q, k) ∈ D → ξ k q = -ξ q k
  equiv : ∀ (g : F4) q k, (q, k) ∈ D → ξ (g q) (g k) = F4.toCLM g * ξ q k * F4.toCLM g⁻¹
  unit_left : ∀ k, (1, k) ∈ D → ξ 1 k = 0
  unit_right : ∀ q, (q, 1) ∈ D → ξ q 1 = 0

theorem isLift_log {B : Set (J →L[ℝ] J)} (hB : IsLogChart B) (hs : ∀ Z ∈ B, -Z ∈ B) :
    IsLift (Dlog B) (fun q k => logF B (Uc q k)) ∧ Dlog B ∈ 𝓝 ((1 : J), (1 : J)) ∧
    ContinuousAt (fun p : J × J => logF B (Uc p.1 p.2)) (1, 1)

theorem exists_lift : ∃ D ξ, IsLift D ξ ∧ D ∈ 𝓝 ((1 : J), (1 : J)) ∧
    ContinuousAt (fun p : J × J => ξ p.1 p.2) (1, 1)

noncomputable def pairDil : J →L[ℝ] J := exp ((c1 / √78 * residA q k) • (1 : J →L[ℝ] J))

noncomputable def pairShape : J →L[ℝ] J :=
  toC (P (expJ ((c26 / (2 * √7)) • (residX q k : J))))

noncomputable def pairRot : J →L[ℝ] J := exp ((2 * c52 / 3) • ξ q k)

noncomputable def Gam : J →L[ℝ] J := pairDil c1 q k * pairShape c26 q k * pairRot c52 ξ q k
```

## Theorem 6.15 (The finite pair transport integrates the three structure channels)

`Γ_c` has values in `Str₊(J)`, is `I` if one argument is `e`, and is equivariant; the dilation and the shape factor are symmetric, the rotation factor is inverted by the exchange; and, if the domain of the lift is a neighborhood of `(e, e)` and the lift is continuous at `(e, e)`, the mixed derivative there is `Σ c_R B_R^iso Π_R (u ⊗ v)`, over the three structure channels.

```lean
-- PairTransport.lean
theorem pair_transport (c1 c26 c52 : ℝ) {D : Set (J × J)} {ξ : J → J → J →L[ℝ] J}
    (hξ : IsLift D ξ) :
    (∀ q k, (q, k) ∈ D → InStrP (Gam c1 c26 c52 ξ q k)) ∧
    (∀ k, (1, k) ∈ D → Gam c1 c26 c52 ξ 1 k = 1) ∧ (∀ q, (q, 1) ∈ D → Gam c1 c26 c52 ξ q 1 = 1) ∧
    (∀ (g : F4) q k, (q, k) ∈ D →
      Gam c1 c26 c52 ξ (g q) (g k) = F4.toCLM g * Gam c1 c26 c52 ξ q k * F4.toCLM g⁻¹) ∧
    (∀ q k, (q, k) ∈ D → pairDil c1 k q = pairDil c1 q k ∧ pairShape c26 k q = pairShape c26 q k ∧
      pairRot c52 ξ q k * pairRot c52 ξ k q = 1 ∧ pairRot c52 ξ k q * pairRot c52 ξ q k = 1) ∧
    (D ∈ 𝓝 ((1 : J), (1 : J)) → ContinuousAt (fun p : J × J => ξ p.1 p.2) (1, 1) → ∀ u v : V,
      mix (fun p => Gam c1 c26 c52 ξ (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J)))) =
        c1 • toC (Biso1 (projR 0 (u ⊗ₜ v))) + c26 • toC (Biso26 (projR 1 (u ⊗ₜ v))) +
          c52 • toC (Biso52 (projR 2 (u ⊗ₜ v))))
```

## Theorem 6.15, the mixed derivative needs a continuous lift

There is a lift `ξ` on a neighborhood of `(e, e)` with (L) and (L₀), but not continuous there, for which the mixed derivative of the theorem does not exist: `Z + V(Z)` for `Z = Log 𝒰(q, k)` and an equivariant odd choice of a derivation `V(Z)` that commutes with `Z` and satisfies `exp V(Z) = 1`. `𝔼` is short for `J →L[ℝ] J`.

```lean
-- LiftContinuity.lean
noncomputable def perV (r : ℝ) (Z : 𝔼) : 𝔼 := (1 / 2 : ℝ) ^ perJ r Z • perW r Z

theorem lift_continuity_needed : ∃ (D : Set (J × J)) (ξ : J → J → 𝔼), IsLift D ξ ∧
    D ∈ 𝓝 ((1 : J), (1 : J)) ∧ ∃ u v : V,
    (∀ s : ℝ, s ≠ 0 → ¬ ContinuousAt
      (fun t : ℝ => Gam 0 0 (3 / 4) ξ (expJ (s • (u : J))) (expJ (t • (v : J)))) 0) ∧
    mix (fun p => Gam 0 0 (3 / 4) ξ (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J)))) ≠
      (0 : ℝ) • toC (Biso1 (projR 0 (u ⊗ₜ v))) + (0 : ℝ) • toC (Biso26 (projR 1 (u ⊗ₜ v))) +
        (3 / 4 : ℝ) • toC (Biso52 (projR 2 (u ⊗ₜ v)))
```

## Lemma 6.16 (The mixed bilinear 2-jet of an equivariant unit-normalized map)

The mixed derivative of `Φ(γ₁(s), γ₂(t))` at the origin does not depend on the curves with given velocities, nor on the chart at the unit, and it is an equivariant bilinear map.

```lean
-- Jets.lean
noncomputable def jet11 (Φ : E × E → F) (o : E) : E →L[ℝ] E →L[ℝ] F :=
  (fderiv ℝ (fderiv ℝ Φ) (o, o)).bilinearComp (ContinuousLinearMap.inl ℝ E E)
    (ContinuousLinearMap.inr ℝ E E)

lemma jet11_apply (Φ : E × E → F) (o w₁ w₂ : E) :
    jet11 Φ o w₁ w₂ = fderiv ℝ (fderiv ℝ Φ) (o, o) (w₁, 0) (0, w₂)

theorem jet11_curves (hΦ : ContDiffAt ℝ 2 Φ (o, o)) (hu : ∀ᶠ x in 𝓝 o, Φ (x, o) = c)
    {γ₁ γ₂ : ℝ → E} {w₁ w₂ : E} (h1 : γ₁ 0 = o) (h2 : γ₂ 0 = o) (d1 : HasDerivAt γ₁ w₁ 0)
    (d2 : HasDerivAt γ₂ w₂ 0) {ψ : F → F'} {ψ' : F →L[ℝ] F'} (hψ : HasFDerivAt ψ ψ' c) :
    mix (fun p => ψ (Φ (γ₁ p.1, γ₂ p.2))) = ψ' (jet11 Φ o w₁ w₂)

theorem mixed_two_jet {K : Type*} (hΦ : ContDiffAt ℝ 2 Φ (o, o))
    (hl : ∀ᶠ y in 𝓝 o, Φ (o, y) = c) (hr : ∀ᶠ x in 𝓝 o, Φ (x, o) = c)
    {a : K → E → E} {a' : K → E →L[ℝ] E} (ha : ∀ g, a g o = o)
    (ha' : ∀ g, HasFDerivAt (a g) (a' g) o) {α : K → F → F} {α' : K → F →L[ℝ] F}
    (hα : ∀ g, HasFDerivAt (α g) (α' g) c)
    (he : ∀ g, ∀ᶠ p in 𝓝 (o, o), Φ (a g p.1, a g p.2) = α g (Φ p)) :
    fderiv ℝ Φ (o, o) = 0 ∧
    (∀ (γ₁ γ₂ : ℝ → E) (w₁ w₂ : E), γ₁ 0 = o → γ₂ 0 = o → HasDerivAt γ₁ w₁ 0 →
      HasDerivAt γ₂ w₂ 0 → mix (fun p => Φ (γ₁ p.1, γ₂ p.2)) = jet11 Φ o w₁ w₂ ∧
      ∀ (ψ : F → F) (ψ' : F →L[ℝ] F), HasFDerivAt ψ ψ' c →
        mix (fun p => ψ (Φ (γ₁ p.1, γ₂ p.2))) = ψ' (jet11 Φ o w₁ w₂)) ∧
    ∀ g w₁ w₂, jet11 Φ o (a' g w₁) (a' g w₂) = α' g (jet11 Φ o w₁ w₂)
```

## Corollary 6.17 (Completeness of the normalized mixed 2-jet on the Albert carrier)

`Hom_{F₄}(V ⊗ V, str(J))` has the basis `B_R^iso Π_R`, `R = 1, 26, 52`. So the mixed jet of an equivariant unit-normalized `Φ` with values in `Str₊(J)` has unique coefficients `d₁, d₂₆, d₅₂`, and Construction 6.14 realizes every triple.

```lean
-- PairTransport.lean
theorem jet_mem_strJ {f : ℝ × ℝ → J →L[ℝ] J} {M : J →L[ℝ] J} (hj : Jet11 f 1 M)
    (hf : ∀ᶠ p in 𝓝 0, InStrP (f p)) : M.toLinearMap ∈ strJ
```

```lean
-- JetComplete.lean
noncomputable def jetHom (d : ℝ × ℝ × ℝ) : IntertwiningMap rhoVV rhoS :=
  d.1 • B1I.comp (projR 0) + d.2.1 • B26I.comp (projR 1) + d.2.2 • B52I.comp (projR 2)

lemma jetHom_apply (d : ℝ × ℝ × ℝ) (θ : V ⊗[ℝ] V) : (jetHom d θ).1 =
    d.1 • Biso1 (projR 0 θ) + d.2.1 • Biso26 (projR 1 θ) + d.2.2 • Biso52 (projR 2 θ)

theorem hom_basis (f : IntertwiningMap rhoVV rhoS) : ∃! d : ℝ × ℝ × ℝ, f = jetHom d

theorem jet_complete {Φ : J × J → J →L[ℝ] J} {D : Set (J × J)} (hD : D ∈ 𝓝 ((1 : J), (1 : J)))
    (hΦ : AnalyticAt ℝ Φ (1, 1)) (hs : ∀ p ∈ D, InStrP (Φ p))
    (hl : ∀ k, ((1 : J), k) ∈ D → Φ (1, k) = 1) (hr : ∀ q, (q, (1 : J)) ∈ D → Φ (q, 1) = 1)
    (he : ∀ (g : F4) q k, (q, k) ∈ D → (g q, g k) ∈ D →
      Φ (g q, g k) = F4.toCLM g * Φ (q, k) * F4.toCLM g⁻¹) :
    (∃ f : IntertwiningMap rhoVV rhoS, ∀ u v : V,
      mix (fun p => Φ (expJ (p.1 • (u : J)), expJ (p.2 • (v : J)))) = toC (f (u ⊗ₜ v)).1) ∧
    ∃! d : ℝ × ℝ × ℝ, ∀ u v : V,
      mix (fun p => Φ (expJ (p.1 • (u : J)), expJ (p.2 • (v : J)))) =
        d.1 • toC (Biso1 (projR 0 (u ⊗ₜ v))) + d.2.1 • toC (Biso26 (projR 1 (u ⊗ₜ v))) +
          d.2.2 • toC (Biso52 (projR 2 (u ⊗ₜ v)))

theorem jet_realized (c : ℝ × ℝ × ℝ) : ∃ (D : Set (J × J)) (ξ : J → J → J →L[ℝ] J),
    IsLift D ξ ∧ D ∈ 𝓝 ((1 : J), (1 : J)) ∧
    AnalyticAt ℝ (fun p : J × J => Gam c.1 c.2.1 c.2.2 ξ p.1 p.2) (1, 1) ∧
    (∀ p ∈ D, InStrP (Gam c.1 c.2.1 c.2.2 ξ p.1 p.2)) ∧
    (∀ k, ((1 : J), k) ∈ D → Gam c.1 c.2.1 c.2.2 ξ 1 k = 1) ∧
    (∀ q, (q, (1 : J)) ∈ D → Gam c.1 c.2.1 c.2.2 ξ q 1 = 1) ∧
    (∀ (g : F4) q k, (q, k) ∈ D → Gam c.1 c.2.1 c.2.2 ξ (g q) (g k) =
      F4.toCLM g * Gam c.1 c.2.1 c.2.2 ξ q k * F4.toCLM g⁻¹) ∧
    ∀ u v : V, mix (fun p =>
        Gam c.1 c.2.1 c.2.2 ξ (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J)))) =
      c.1 • toC (Biso1 (projR 0 (u ⊗ₜ v))) + c.2.1 • toC (Biso26 (projR 1 (u ⊗ₜ v))) +
        c.2.2 • toC (Biso52 (projR 2 (u ⊗ₜ v)))
```

## Lemma 6.18 (Finite orderings first separate at bidegree (2,2))

For analytic `X, Y` that vanish on both axes, `log(e^X e^Y) - log(e^Y e^X) = s²t² [X₁₁, Y₁₁] + O₅`. Both products have the mixed jet `X₁₁ + Y₁₁` and agree through degree three.

```lean
-- Jets.lean
-- assumes [CompleteSpace 𝔸]
theorem ordering {X Y : ℝ × ℝ → 𝔸} (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0)
    (hX1 : ∀ᶠ s in 𝓝 (0 : ℝ), X (s, 0) = 0) (hX2 : ∀ᶠ t in 𝓝 (0 : ℝ), X (0, t) = 0)
    (hY1 : ∀ᶠ s in 𝓝 (0 : ℝ), Y (s, 0) = 0) (hY2 : ∀ᶠ t in 𝓝 (0 : ℝ), Y (0, t) = 0) :
    (∀ᶠ p in 𝓝 0, exp (logOne (exp (X p) * exp (Y p))) = exp (X p) * exp (Y p) ∧
      exp (logOne (exp (Y p) * exp (X p))) = exp (Y p) * exp (X p)) ∧
    ((fun p : ℝ × ℝ => logOne (exp (X p) * exp (Y p)) - logOne (exp (Y p) * exp (X p)) -
      (p.1 ^ 2 * p.2 ^ 2) • (mix X * mix Y - mix Y * mix X)) =O[𝓝 0] fun p => ‖p‖ ^ 5) ∧
    ((fun p : ℝ × ℝ => logOne (exp (X p) * exp (Y p)) - logOne (exp (Y p) * exp (X p))) =O[𝓝 0]
      fun p => ‖p‖ ^ 4) ∧
    Jet11 (fun p => logOne (exp (X p) * exp (Y p))) 0 (mix X + mix Y) ∧
    Jet11 (fun p => logOne (exp (Y p) * exp (X p))) 0 (mix X + mix Y) ∧
    mix (fun p => logOne (exp (X p) * exp (Y p))) = mix X + mix Y ∧
    mix (fun p => logOne (exp (Y p) * exp (X p))) = mix X + mix Y
```

## Proposition 6.20 (Parity and operator type of the off-structure fields)

`K₂₇₃(k, q) = -K₂₇₃(q, k)` and `S₃₂₄(k, q) = S₃₂₄(q, k)`; both have trace zero; `K* = -K`, `S* = S`. `exp(γK) ∈ SO(V)`, and `exp(γS)` is positive self-adjoint of determinant one. For a nonzero gate and generic arguments neither, extended by the identity on `ℝe`, lies in `Str₊(J)`.

```lean
-- OffStructure.lean
noncomputable def AO (i : Fin 5) (θ : V ⊗[ℝ] V) : Module.End ℝ V where
  toFun z := AR i (projR i θ ⊗ₜ z)
  map_add' x y := by rw [tmul_add, map_add]
  map_smul' r x := by rw [tmul_smul, map_smul]; rfl

noncomputable def lg (q : J) : V := pi0 (logJ q)

noncomputable def K273 (q k : J) : Module.End ℝ V := AO 3 (lg q ⊗ₜ lg k)

noncomputable def S324 (q k : J) : Module.End ℝ V := AO 4 (lg q ⊗ₜ lg k)

theorem parity_off (q k : J) :
    (K273 k q = -K273 q k ∧ S324 k q = S324 q k) ∧
    (LinearMap.trace ℝ V (K273 q k) = 0 ∧ LinearMap.trace ℝ V (S324 q k) = 0) ∧
    (adjoint (K273 q k) = -K273 q k ∧ adjoint (S324 q k) = S324 q k) ∧
    ∀ γ : ℝ, ((∀ x y, ⟪exp (γ • toV (K273 q k)) x, exp (γ • toV (K273 q k)) y⟫ = ⟪x, y⟫) ∧
        LinearMap.det (exp (γ • toV (K273 q k))).toLinearMap = 1) ∧
      star (exp (γ • toV (S324 q k))) = exp (γ • toV (S324 q k)) ∧
      (∀ x ≠ 0, 0 < ⟪exp (γ • toV (S324 q k)) x, x⟫) ∧
      LinearMap.det (exp (γ • toV (S324 q k))).toLinearMap = 1
```

```lean
-- OffGeneric.lean
noncomputable def hat (A : V →L[ℝ] V) : J →L[ℝ] J := scal + ext0 A

lemma hat_apply (A : V →L[ℝ] V) (y : J) : hat A y = (tr y / 3) • (1 : J) + (A (pi0 y) : J)

noncomputable def offOp (i : Fin 5) (γ : ℝ) (p : V × V) : V →L[ℝ] V := γ • toV (AO i (p.1 ⊗ₜ p.2))

theorem generic_off {γ : ℝ} (hγ : γ ≠ 0) :
    (IsOpen {p : V × V | ¬ InStrP (hat (exp (offOp 3 γ p)))} ∧
      Dense {p : V × V | ¬ InStrP (hat (exp (offOp 3 γ p)))}) ∧
    (IsOpen {p : V × V | ¬ InStrP (hat (exp (offOp 4 γ p)))} ∧
      Dense {p : V × V | ¬ InStrP (hat (exp (offOp 4 γ p)))}) ∧
    ∀ p : V × V, InStrP (hat (exp (offOp 4 γ p))) ↔ Pr 4 (p.1 ⊗ₜ p.2) = 0

theorem generic_off_structure {γ₁ γ₂ : ℝ} (h1 : γ₁ ≠ 0) (h2 : γ₂ ≠ 0) :
    ∃ G : Set (V × V), IsOpen G ∧ Dense G ∧
      (∀ q ∈ Om, ∀ k ∈ Om, (lg q, lg k) ∈ G →
        ¬ InStrP (hat (exp (γ₁ • toV (K273 q k)))) ∧ ¬ InStrP (hat (exp (γ₂ • toV (S324 q k))))) ∧
      ∀ u v : V, ∃ q ∈ Om, ∃ k ∈ Om, lg q = u ∧ lg k = v
```

## Construction 6.21 (The off-structure finite action)

`O_γ = exp(γ₃₂₄ S₃₂₄) exp(γ₂₇₃ K₂₇₃)` on `V`, extended by the identity on `ℝe` to `Ô_γ`; it is invertible with determinant one, fixes `e` and is `F₄`-equivariant. The reversed order has the same mixed jet, and the logarithms of the two orders differ by `s²t² [γ₃₂₄ S₃₂₄, γ₂₇₃ K₂₇₃] + O(5)`; for nonzero gates the two are different operators.

```lean
-- Composite.lean
noncomputable def Oo (γ₂₇₃ γ₃₂₄ : ℝ) (q k : J) : V →L[ℝ] V :=
  exp (γ₃₂₄ • toV (S324 q k)) * exp (γ₂₇₃ • toV (K273 q k))

noncomputable def Ohat (γ₂₇₃ γ₃₂₄ : ℝ) (q k : J) : J →L[ℝ] J := hat (Oo γ₂₇₃ γ₃₂₄ q k)

theorem offStructure_action (γ₂₇₃ γ₃₂₄ : ℝ) (q k : J) :
    (∀ y, Ohat γ₂₇₃ γ₃₂₄ q k y = (1 / 3 * tr y) • (1 : J) + (Oo γ₂₇₃ γ₃₂₄ q k (pi0 y) : J)) ∧
    LinearMap.det (Oo γ₂₇₃ γ₃₂₄ q k).toLinearMap = 1 ∧ IsUnit (Ohat γ₂₇₃ γ₃₂₄ q k) ∧
    Ohat γ₂₇₃ γ₃₂₄ q k 1 = 1 ∧
    ∀ B Q : Module.End ℝ V, B.IsPositive → (∀ x y, ⟪Q x, Q y⟫ = ⟪x, y⟫) →
      (Oo γ₂₇₃ γ₃₂₄ q k).toLinearMap = B * Q →
      B = (exp (γ₃₂₄ • toV (S324 q k))).toLinearMap ∧
      Q = (exp (γ₂₇₃ • toV (K273 q k))).toLinearMap

noncomputable def OoRev (γ₂₇₃ γ₃₂₄ : ℝ) (q k : J) : V →L[ℝ] V :=
  exp (γ₂₇₃ • toV (K273 q k)) * exp (γ₃₂₄ • toV (S324 q k))

lemma off_commutator : ∃ u v : V,
    AO 4 (u ⊗ₜ v) * AO 3 (u ⊗ₜ v) - AO 3 (u ⊗ₜ v) * AO 4 (u ⊗ₜ v) ≠ 0

theorem offStructure_order (γ₂₇₃ γ₃₂₄ : ℝ) :
    (∀ u v : V, let X := γ₃₂₄ • toV (AO 4 (u ⊗ₜ v)); let Y := γ₂₇₃ • toV (AO 3 (u ⊗ₜ v))
      mix (fun p => Oo γ₂₇₃ γ₃₂₄ (qk (u : J) v p).1 (qk (u : J) v p).2) = X + Y ∧
      mix (fun p => OoRev γ₂₇₃ γ₃₂₄ (qk (u : J) v p).1 (qk (u : J) v p).2) = X + Y ∧
      (fun p : ℝ × ℝ => logOne (Oo γ₂₇₃ γ₃₂₄ (qk (u : J) v p).1 (qk (u : J) v p).2) -
        logOne (OoRev γ₂₇₃ γ₃₂₄ (qk (u : J) v p).1 (qk (u : J) v p).2) -
          (p.1 ^ 2 * p.2 ^ 2) • (X * Y - Y * X)) =O[𝓝 0] fun p => ‖p‖ ^ 5) ∧
    (γ₂₇₃ ≠ 0 → γ₃₂₄ ≠ 0 → ∃ q ∈ Om, ∃ k ∈ Om, Oo γ₂₇₃ γ₃₂₄ q k ≠ OoRev γ₂₇₃ γ₃₂₄ q k)
```

```lean
-- BlockParts.lean
theorem Ohat_map (γ₂₇₃ γ₃₂₄ : ℝ) (g : F4) (q k y : J) :
    Ohat γ₂₇₃ γ₃₂₄ (g q) (g k) (g y) = g (Ohat γ₂₇₃ γ₃₂₄ q k y)
```

## Theorem 6.22 (The composite pair operator and its five effective coefficients)

Let `ξ` be a lift whose domain is a neighborhood of `(e, e)` and which is continuous at `(e, e)`. The compressed mixed jet of `M = Γ_c Ô_γ` is `Σ c_R^eff A_R Π_R` with `c₁^eff = √(26/27) c₁`, `c₂₆^eff = (√7/3) c₂₆`, `c₅₂^eff = -c₅₂`, and `γ₂₇₃, γ₃₂₄`. The map from the five parameters to the five-channel bank is a bijection. The compression to `V` is needed for `26` only.

```lean
-- Composite.lean
noncomputable def Mm (c1 c26 c52 γ₂₇₃ γ₃₂₄ : ℝ) (ξ : J → J → J →L[ℝ] J) (q k : J) : J →L[ℝ] J :=
  Gam c1 c26 c52 ξ q k * Ohat γ₂₇₃ γ₃₂₄ q k

-- assumes hξ : IsLift D ξ; hD : D ∈ 𝓝 (1, 1); hc : ContinuousAt (fun p ↦ ξ p.1 p.2) (1, 1)
theorem composite_jet (c1 c26 c52 γ₂₇₃ γ₃₂₄ : ℝ) (u v : V) :
    mix (fun p => Mm c1 c26 c52 γ₂₇₃ γ₃₂₄ ξ (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J)))) =
      c1 • toC (Biso1 (projR 0 (u ⊗ₜ v))) + c26 • toC (Biso26 (projR 1 (u ⊗ₜ v))) +
        c52 • toC (Biso52 (projR 2 (u ⊗ₜ v))) +
        ext0 (γ₂₇₃ • toV (AO 3 (u ⊗ₜ v)) + γ₃₂₄ • toV (AO 4 (u ⊗ₜ v)))

-- assumes hξ : IsLift D ξ; hD : D ∈ 𝓝 (1, 1); hc : ContinuousAt (fun p ↦ ξ p.1 p.2) (1, 1)
theorem composite_coefficients (c1 c26 c52 γ₂₇₃ γ₃₂₄ : ℝ) (u v z : V) :
    pi0 (mix (fun p => Mm c1 c26 c52 γ₂₇₃ γ₃₂₄ ξ (expJ (p.1 • (u : J)))
      (expJ (p.2 • (v : J)))) (z : J)) =
    (c1 * √(26 / 27)) • AR 0 (projR 0 (u ⊗ₜ v) ⊗ₜ z) +
      (c26 * (√7 / 3)) • AR 1 (projR 1 (u ⊗ₜ v) ⊗ₜ z) + (-c52) • AR 2 (projR 2 (u ⊗ₜ v) ⊗ₜ z) +
      γ₂₇₃ • AR 3 (projR 3 (u ⊗ₜ v) ⊗ₜ z) + γ₃₂₄ • AR 4 (projR 4 (u ⊗ₜ v) ⊗ₜ z)

-- assumes hξ : IsLift D ξ; hD : D ∈ 𝓝 (1, 1); hc : ContinuousAt (fun p ↦ ξ p.1 p.2) (1, 1)
theorem composite_complete (Ψ : IntertwiningMap (rhoVV.tprod rhoV) rhoV) :
    ∃! c : Fin 5 → ℝ, ∀ u v z : V, Ψ ((u ⊗ₜ v) ⊗ₜ z) =
      pi0 (mix (fun p => Mm (c 0) (c 1) (c 2) (c 3) (c 4) ξ (expJ (p.1 • (u : J)))
        (expJ (p.2 • (v : J)))) (z : J))

-- assumes hξ : IsLift D ξ; hD : D ∈ 𝓝 (1, 1); hc : ContinuousAt (fun p ↦ ξ p.1 p.2) (1, 1)
theorem compression_needed (c1 c26 c52 γ₂₇₃ γ₃₂₄ : ℝ) :
    (∀ u v z : V, mix (fun p => Mm c1 c26 c52 γ₂₇₃ γ₃₂₄ ξ (expJ (p.1 • (u : J)))
        (expJ (p.2 • (v : J)))) (z : J) =
      (c26 / √28 * (1 / 3 * ⟪pi0 (cross (u : J) v), z⟫)) • (1 : J) +
      (pi0 (mix (fun p => Mm c1 c26 c52 γ₂₇₃ γ₃₂₄ ξ (expJ (p.1 • (u : J)))
        (expJ (p.2 • (v : J)))) (z : J)) : J)) ∧
    (c26 ≠ 0 → ∃ u v z : V, mix (fun p => Mm c1 c26 c52 γ₂₇₃ γ₃₂₄ ξ (expJ (p.1 • (u : J)))
        (expJ (p.2 • (v : J)))) (z : J) ∉ V)
```

## Construction 6.24 (The canonical 2-jet edge operator)

`Γ^jet_c(Θ) = exp(Σ c_R B_R^iso Π_R Θ) ∈ Str₊(J)`, or the three exponentials in any order. Its mixed jet is that of `Γ_c`, for a lift whose domain is a neighborhood of `(e, e)` and which is continuous at `(e, e)`; its terms of the bidegrees `(2,1)` and `(1,2)` are zero. Those of `Γ_c` are `c₁/(6√78) ⟨u∘u, v⟩ I + c₂₆/(4√7) L_{Π_V(u∘(u∘v) + (u∘u)∘v)}` and the same with `u, v` exchanged, and `⅙ ⟨u∘u, v⟩ = ½ d_N(u, u, v)`. So the two agree to degree three only for `c₁ = c₂₆ = 0`.

```lean
-- StrExp.lean
theorem inStrP_exp_str {A : Module.End ℝ J} (hA : A ∈ strJ) : InStrP (exp (toC A))
```

```lean
-- JetEdge.lean
def Jet3 (f : ℝ × ℝ → W) (c w a b : W) : Prop :=
  (fun p => f p - (c + (p.1 * p.2) • w + (p.1 ^ 2 * p.2) • a + (p.1 * p.2 ^ 2) • b)) =O[𝓝 0]
    fun p => ‖p‖ ^ 4

noncomputable def GamJet (c1 c26 c52 : ℝ) (θ : V ⊗[ℝ] V) : J →L[ℝ] J :=
  exp (c1 • toC (Biso1 (projR 0 θ)) + c26 • toC (Biso26 (projR 1 θ)) +
    c52 • toC (Biso52 (projR 2 θ)))

noncomputable def expo (c1 c26 c52 : ℝ) (θ : V ⊗[ℝ] V) : J →L[ℝ] J :=
  toC (jetHom (c1, c26, c52) θ).1

theorem GamJet_mem (c1 c26 c52 : ℝ) (θ : V ⊗[ℝ] V) : InStrP (GamJet c1 c26 c52 θ)

theorem jet3_resid (u v : J) : Jet3 (fun p => resid (qk u v p).1 (qk u v p).2) 0 (u * v)
    ((1 / 4 : ℝ) • (u * (u * v) + (u * u) * v)) ((1 / 4 : ℝ) • (v * (v * u) + (v * v) * u))

theorem jet3_residA (u v : V) :
    Jet3 (fun p => residA (qk (u : J) v p).1 (qk (u : J) v p).2) 0 (1 / 3 * ⟪(u : J), v⟫)
      (1 / 6 * ⟪(u : J) * u, v⟫) (1 / 6 * ⟪(v : J) * v, u⟫) ∧
    1 / 6 * ⟪(u : J) * u, (v : J)⟫ = 1 / 2 * dN (u : J) u v

theorem jet3_residX (u v : V) :
    Jet3 (fun p => (residX (qk (u : J) v p).1 (qk (u : J) v p).2 : J)) 0 (vm u v : J)
      ((1 / 4 : ℝ) • (pi0 ((u : J) * (u * v) + (u * u) * v) : J))
      ((1 / 4 : ℝ) • (pi0 ((v : J) * (v * u) + (v * v) * u) : J))

noncomputable def cubicGam (c1 c26 : ℝ) (u v : V) : J →L[ℝ] J :=
  (c1 / (6 * √78) * ⟪(u : J) * u, v⟫) • 1 +
    (c26 / (4 * √7)) • toC (L (pi0 ((u : J) * (u * v) + (u * u) * v) : J))

-- assumes hξ : IsLift D ξ; hD : D ∈ 𝓝 (1, 1); hc : ContinuousAt (fun p ↦ ξ p.1 p.2) (1, 1)
theorem jet3_Gam (u v : V) :
    Jet3 (fun p => Gam c1 c26 c52 ξ (qk (u : J) v p).1 (qk (u : J) v p).2) 1
      (expo c1 c26 c52 (u ⊗ₜ v)) (cubicGam c1 c26 u v) (cubicGam c1 c26 v u)

-- assumes hξ : IsLift D ξ; hD : D ∈ 𝓝 (1, 1); hc : ContinuousAt (fun p ↦ ξ p.1 p.2) (1, 1)
theorem jet_edge :
    (∀ θ, InStrP (GamJet c1 c26 c52 θ)) ∧
    (∀ u v : V, mix (fun p => GamJet c1 c26 c52 ((p.1 • u) ⊗ₜ (p.2 • v))) =
        c1 • toC (Biso1 (projR 0 (u ⊗ₜ v))) + c26 • toC (Biso26 (projR 1 (u ⊗ₜ v))) +
          c52 • toC (Biso52 (projR 2 (u ⊗ₜ v))) ∧
      mix (fun p => GamJet c1 c26 c52 ((p.1 • u) ⊗ₜ (p.2 • v))) =
        mix (fun p => Gam c1 c26 c52 ξ (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J))))) ∧
    (∀ u v : V, Jet3 (fun p => GamJet c1 c26 c52 ((p.1 • u) ⊗ₜ (p.2 • v))) 1
        (expo c1 c26 c52 (u ⊗ₜ v)) 0 0 ∧
      Jet3 (fun p => Gam c1 c26 c52 ξ (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J)))) 1
        (expo c1 c26 c52 (u ⊗ₜ v)) (cubicGam c1 c26 u v) (cubicGam c1 c26 v u)) ∧
    ((∀ u v : V, (fun p : ℝ × ℝ => Gam c1 c26 c52 ξ (expJ (p.1 • (u : J))) (expJ (p.2 • (v : J))) -
        GamJet c1 c26 c52 ((p.1 • u) ⊗ₜ (p.2 • v))) =O[𝓝 0] fun p => ‖p‖ ^ 4) ↔
      c1 = 0 ∧ c26 = 0)

theorem jet_edge_bidegrees (c1 c26 c52 s t : ℝ) (u v : V) :
    GamJet c1 c26 c52 ((s • u) ⊗ₜ (t • v)) = exp ((s * t) • expo c1 c26 c52 (u ⊗ₜ v)) ∧
    HasSum (fun m : ℕ => (s ^ m * t ^ m) • ((m.factorial : ℝ)⁻¹ • expo c1 c26 c52 (u ⊗ₜ v) ^ m))
      (GamJet c1 c26 c52 ((s • u) ⊗ₜ (t • v)))

noncomputable def GamSep (c1 c26 c52 : ℝ) (π : Equiv.Perm (Fin 3)) (θ : V ⊗[ℝ] V) : J →L[ℝ] J :=
  exp (expoR c1 c26 c52 θ (π 0)) * exp (expoR c1 c26 c52 θ (π 1)) * exp (expoR c1 c26 c52 θ (π 2))

theorem jet_edge_ordered (c1 c26 c52 : ℝ) (π : Equiv.Perm (Fin 3)) :
    (∀ θ, InStrP (GamSep c1 c26 c52 π θ)) ∧ ∀ u v : V,
      Jet3 (fun p => GamSep c1 c26 c52 π ((p.1 • u) ⊗ₜ (p.2 • v))) 1
        (expo c1 c26 c52 (u ⊗ₜ v)) 0 0 ∧
      mix (fun p => GamSep c1 c26 c52 π ((p.1 • u) ⊗ₜ (p.2 • v))) =
        c1 • toC (Biso1 (projR 0 (u ⊗ₜ v))) + c26 • toC (Biso26 (projR 1 (u ⊗ₜ v))) +
          c52 • toC (Biso52 (projR 2 (u ⊗ₜ v)))
```

## Construction 6.26 (Context-gauge completion) and Lemma 4.8

`Σ_j α_ij E_ij w_j = G_i Σ_j α_ij B_ij (G_j⁻¹ w_j)`. A vertex gauge conjugates the path curvature and the triangle holonomy.

```lean
-- Defect.lean
def gaugedEdge (B : ι → ι → W →ₗ[K] W) (G : ι → W ≃ₗ[K] W) (i j : ι) : W →ₗ[K] W :=
  (G i).toLinearMap ∘ₗ B i j ∘ₗ (G j).symm.toLinearMap

theorem gauged_layer (B : ι → ι → W →ₗ[K] W) (G : ι → W ≃ₗ[K] W) (i : ι) (s : Finset ι)
    (α : ι → ι → K) (w : ι → W) :
    ∑ j ∈ s, α i j • gaugedEdge B G i j (w j) =
      G i (∑ j ∈ s, α i j • B i j ((G j).symm (w j)))

theorem gaugedEdge_curvature (B : ι → ι → W →ₗ[K] W) (G : ι → W ≃ₗ[K] W) (i j k : ι) :
    gaugedEdge B G i k - gaugedEdge B G i j ∘ₗ gaugedEdge B G j k =
      (G i).toLinearMap ∘ₗ (B i k - B i j ∘ₗ B j k) ∘ₗ (G k).symm.toLinearMap

theorem gaugedEdge_holonomy (B : ι → ι → W ≃ₗ[K] W) (G : ι → W ≃ₗ[K] W) (i j k : ι) :
    (G i * B i j * (G j)⁻¹) * (G j * B j k * (G k)⁻¹) * (G i * B i k * (G k)⁻¹)⁻¹ =
      G i * (B i j * B j k * (B i k)⁻¹) * (G i)⁻¹
```

## Lemma 6.28 (A vertex gauge carries the entire defect interface)

`∂_i = ∂₀ G_i⁻¹`, `Q_i = G_i Q₀` is a defect interface with `Π_ker,i = G_i Π_ker G_i⁻¹`, and `∂₀ B_ij = R_ij ∂₀` implies `∂_i E_ij = R_ij ∂_j`.

```lean
-- Defect.lean
def DefectInterface.gauge (S : DefectInterface K W D) (g : W ≃ₗ[K] W) : DefectInterface K W D where
  d := S.d ∘ₗ g.symm.toLinearMap
  Q := g.toLinearMap ∘ₗ S.Q
  dQ := by ext σ; simp

theorem DefectInterface.gauge_interface (S : DefectInterface K W D) (G : ι → W ≃ₗ[K] W) :
    (∀ i, Function.Surjective (S.gauge (G i)).d ∧
      (S.gauge (G i)).d ∘ₗ (S.gauge (G i)).Q = LinearMap.id) ∧
      (∀ i, (S.gauge (G i)).proj =
        (G i).toLinearMap ∘ₗ S.proj ∘ₗ (G i).symm.toLinearMap) ∧
      ∀ (B : ι → ι → W →ₗ[K] W) (R : ι → ι → D →ₗ[K] D),
        (∀ i j, S.d ∘ₗ B i j = R i j ∘ₗ S.d) →
          ∀ i j, (S.gauge (G i)).d ∘ₗ gaugedEdge B G i j = R i j ∘ₗ (S.gauge (G j)).d
```

## Corollary 6.29

If `∂_j w_j = σ_j` for the sources, then the aggregate `p_i = Σ α_ij E_ij w_j` satisfies `∂_i p_i = σ_i^R = Σ α_ij R_ij σ_j`, and its closure at that target is `p_i` itself.

```lean
-- Defect.lean
theorem DefectInterface.certificate_transport (S : DefectInterface K W D) (G : ι → W ≃ₗ[K] W)
    (B : ι → ι → W →ₗ[K] W) (R : ι → ι → D →ₗ[K] D) (h : ∀ i j, S.d ∘ₗ B i j = R i j ∘ₗ S.d)
    (s : Finset ι) (α : ι → ι → K) (w : ι → W) (σ : ι → D)
    (hw : ∀ j ∈ s, (S.gauge (G j)).d (w j) = σ j) (i : ι) :
    let p := ∑ j ∈ s, α i j • gaugedEdge B G i j (w j)
    let σR := ∑ j ∈ s, α i j • R i j (σ j)
    (S.gauge (G i)).d p = σR ∧ (S.gauge (G i)).Q σR + (S.gauge (G i)).proj p = p
```

## Section 6.12, the closure gate, equation (6.3)

`y(g) = ỹ + g Q (σ̄ - ∂ ỹ)`. `y(0) = ỹ`, `∂ y(1) = σ̄`, `y(g)` is the closure at the target `(1 - g) ∂ ỹ + g σ̄`; `y(g) = ỹ` exactly for `g = 0` or `σ̄ = ∂ ỹ`, and `∂ y(g) = σ̄` exactly for `g = 1` or `σ̄ = ∂ ỹ`.

```lean
-- Defect.lean
def DefectInterface.gate (g : K) (σ : D) (y : W) : W := y + g • S.Q (σ - S.d y)

lemma DefectInterface.d_gate (g : K) (σ : D) (y : W) :
    S.d (S.gate g σ y) = (1 - g) • S.d y + g • σ

theorem DefectInterface.gate_endpoints (σ : D) (y : W) :
    S.gate 0 σ y = y ∧ S.d (S.gate 1 σ y) = σ ∧ S.gate 1 σ y = S.close σ y ∧
      ∀ g : K, S.gate g σ y = S.close ((1 - g) • S.d y + g • σ) y

theorem DefectInterface.gate_eq_iff (g : K) (σ : D) (y : W) :
    S.gate g σ y = y ↔ g = 0 ∨ σ - S.d y = 0

theorem DefectInterface.d_gate_eq_iff (g : K) (σ : D) (y : W) :
    S.d (S.gate g σ y) = σ ↔ g = 1 ∨ σ - S.d y = 0
```

## Theorem 6.31 (The canonical fixed-frame block)

(1) Equivariance under the pointwise stabilizer of the frame. (2) Equivariance under permutations of the tokens that preserve the candidate sets, the triples and their weights. (3) The compressed mixed jet of the edge operator realizes every element of the five-channel bank, with the coefficients of Theorem 6.22. (4) `F^E = G_i F^B G_k⁻¹`, `H^E = G_i H^B G_i⁻¹`. (5) Transport of the certificates under the intertwining hypothesis. At zero gates the block is `y_i = Σ_j softmax_j(⟨u_i, v_j⟩/√26) w_j`.

```lean
-- BlockProps.lean
-- assumes hh : ∀ (i : Fin 3), ↑h (e i) = e i
noncomputable def offAct : Eoff e →ₗ[ℝ] Eoff e :=
  h.1.toLinearMap.restrict fun x hx => by
    rw [mem_Eoff] at hx ⊢
    intro a
    have h1 := peirce1_map h (e a) x
    rw [hh a, hx a, F4.map_zero] at h1
    exact h1

-- assumes he : IsFrame e; hh : ∀ (i : Fin 3), ↑h (e i) = e i
noncomputable def viewAct (a : Fin 3) : Jh (e a) →ₗ[ℝ] Jh (e a) :=
  h.1.toLinearMap.restrict fun x hx => by
    have h1 := half_of_mem (he.idem a) hx
    have h2 := peirceHalf_map h (e a) x
    rw [hh a, h1] at h2
    change h x ∈ Jh (e a)
    rw [← h2]
    exact half_mem (he.idem a) _

-- assumes hh : ∀ (i : Fin 3), ↑h (e i) = e i
theorem interface_equivariant (he : IsFrame e) :
    ((∀ x, (strictInterface he).d (h x) = offAct hh ((strictInterface he).d x)) ∧
      ∀ σ, (strictInterface he).Q (offAct hh σ) = h ((strictInterface he).Q σ)) ∧
    ∀ a, (∀ x, (peirceInterface he a).d (h x) = viewAct he hh a ((peirceInterface he a).d x)) ∧
      ∀ σ, (peirceInterface he a).Q (viewAct he hh a σ) = h ((peirceInterface he a).Q σ)

theorem block_equivariant (h : F4) (ρ : D →ₗ[ℝ] D) (hB : IsLogChart B)
    (hd : ∀ x, S₀.d (h x) = ρ (S₀.d x)) (hQ : ∀ σ, S₀.Q (ρ σ) = h (S₀.Q σ)) (i : ι) :
    (F.move (fun _ => h) (fun _ => ρ)).out B S₀ g R 1 i = h (F.out B S₀ g R 1 i)

-- assumes hB : IsLogChart B
theorem block_spin_equivariant {e : Fin 3 → J} (he : IsFrame e) {h : F4}
    (hh : ∀ i, h (e i) = e i) :
    (∀ (F : Fields ι (Eoff e)) (i : ι),
      (F.move (fun _ => h) (fun _ => offAct hh)).out B (strictInterface he) g R 1 i =
        h (F.out B (strictInterface he) g R 1 i)) ∧
    ∀ (a : Fin 3) (F : Fields ι (Jh (e a))) (i : ι),
      (F.move (fun _ => h) (fun _ => viewAct he hh a)).out B (peirceInterface he a) g R 1 i =
        h (F.out B (peirceInterface he a) g R 1 i)

def Routing.relabel : Routing ι where
  S i := (R.S (π.symm i)).map π.toEmbedding
  T i := (R.T (π.symm i)).map (π.prodCongr π).toEmbedding
  ν i j k := R.ν (π.symm i) (π.symm j) (π.symm k)

def Fields.relabel : Fields ι D where
  hQ i := F.hQ (π.symm i)
  hK i := F.hK (π.symm i)
  w i := F.w (π.symm i)
  σ i := F.σ (π.symm i)
  pdata i := F.pdata (π.symm i)
  plearned i := F.plearned (π.symm i)

theorem block_permutation (B : Set (J →L[ℝ] J)) (hS : ∀ i, R.S (π i) = (R.S i).map π.toEmbedding)
    (hT : ∀ i, R.T (π i) = (R.T i).map (π.prodCongr π).toEmbedding)
    (hν : ∀ i j k, R.ν (π i) (π j) (π k) = R.ν i j k) (i : ι) :
    (F.relabel π).out B S₀ g R 1 (π i) = F.out B S₀ g R 1 i

theorem block_jet (F : ℝ × ℝ → Fields ι D) (i j : ι) (u v z : V)
    (hu : ∀ p, (F p).hQ i = p.1 • (u : J)) (hv : ∀ p, (F p).hK j = p.2 • (v : J)) :
    pi0 (mix (fun p => (F p).edgeC g 1 i j) (z : J)) =
      (g.c1 * √(26 / 27)) • AR 0 (projR 0 (u ⊗ₜ v) ⊗ₜ z) +
      (g.c26 * (√7 / 3)) • AR 1 (projR 1 (u ⊗ₜ v) ⊗ₜ z) +
      (-g.c52) • AR 2 (projR 2 (u ⊗ₜ v) ⊗ₜ z) + g.γ₂₇₃ • AR 3 (projR 3 (u ⊗ₜ v) ⊗ₜ z) +
      g.γ₃₂₄ • AR 4 (projR 4 (u ⊗ₜ v) ⊗ₜ z)

theorem block_jet_complete (F : V → V → ℝ × ℝ → Fields ι D) (i j : ι)
    (hu : ∀ u v p, (F u v p).hQ i = p.1 • (u : J)) (hv : ∀ u v p, (F u v p).hK j = p.2 • (v : J))
    (Ψ : IntertwiningMap (rhoVV.tprod rhoV) rhoV) :
    ∃! c : Fin 5 → ℝ, ∀ u v z : V, Ψ ((u ⊗ₜ v) ⊗ₜ z) =
      pi0 (mix (fun p => (F u v p).edgeC { g with
        c1 := c 0, c26 := c 1, c52 := c 2, γ₂₇₃ := c 3, γ₃₂₄ := c 4 } 1 i j) (z : J))

theorem block_curvature (B : Set (J →L[ℝ] J)) :
    (∀ i j k, F.curv B g R r i j k = (F.G B g R r i).toLinearMap ∘ₗ
      (F.edge g r i k - F.edge g r i j ∘ₗ F.edge g r j k) ∘ₗ
        (F.G B g R r k).symm.toLinearMap) ∧
    ∃ B' E' : ι → ι → J ≃ₗ[ℝ] J, (∀ i j, (B' i j).toLinearMap = F.edge g r i j) ∧
      (∀ i j, (E' i j).toLinearMap = F.E B g R r i j) ∧
      ∀ i j k, E' i j * E' j k * (E' i k)⁻¹ =
        F.G B g R r i * (B' i j * B' j k * (B' i k)⁻¹) * (F.G B g R r i)⁻¹

theorem block_certificates (B : Set (J →L[ℝ] J)) (Rm : ι → ι → D →ₗ[ℝ] D)
    (h : ∀ i j, S₀.d ∘ₗ F.edge g r i j = Rm i j ∘ₗ S₀.d) :
    (∀ i j, (S₀.gauge (F.G B g R r i)).d ∘ₗ F.E B g R r i j =
      Rm i j ∘ₗ (S₀.gauge (F.G B g R r j)).d) ∧
    ∀ i, (∀ j ∈ R.S i, (S₀.gauge (F.G B g R r j)).d (F.w j) = F.σ j) →
      let p := ∑ j ∈ R.S i, F.α g R r i j • F.E B g R r i j (F.w j)
      let σR := ∑ j ∈ R.S i, F.α g R r i j • Rm i j (F.σ j)
      (S₀.gauge (F.G B g R r i)).d p = σR ∧ (S₀.gauge (F.G B g R r i)).close σR p = p

theorem block_zero_gate (B : Set (J →L[ℝ] J)) (h : g = ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, √26,
    0, 0, 0⟩) (i : ι) :
    F.G B g R 1 i = LinearEquiv.refl ℝ J ∧ F.wtri B g R 1 i = 0 ∧
    F.out B S₀ g R 1 i = ∑ j ∈ R.S i,
      softmax (R.S i) (fun j => ⟪pi0 (F.hQ i), pi0 (F.hK j)⟫ / √26) j • F.w j
```

## Proposition 7.1 (The associated-bundle block, conditionally)

Under independent frame changes `h_i` with `r_ij ↦ h_i⁻¹ r_ij h_j` one has `B_ij ↦ h_i⁻¹ B_ij h_j` and `E_ij ↦ h_i⁻¹ E_ij h_j`, for all `h_i` in `F₄`. For `h_i` in `Spin(8)` the closure targets move with `h_i⁻¹`, and the output of the receiver `i` moves by `h_i⁻¹`.

```lean
-- Block.lean
noncomputable def moveR (i j : ι) : F4 := h i * r i j * (h j)⁻¹

noncomputable def Fields.move : Fields ι D where
  hQ i := h i (F.hQ i)
  hK i := h i (F.hK i)
  w i := h i (F.w i)
  σ i := ρ i (F.σ i)
  pdata i := h i (F.pdata i)
  plearned i := h i (F.plearned i)
```

```lean
-- BlockProps.lean
theorem associated_bundle_block (hB : IsLogChart B) (h : ι → F4) (ρ : ι → D →ₗ[ℝ] D) :
    let r' : ι → ι → F4 := fun i j => (h i)⁻¹ * r i j * h j
    let F' := F.move (fun i => (h i)⁻¹) ρ
    (∀ i j x, F'.edge g r' i j x = (h i)⁻¹ (F.edge g r i j (h j x))) ∧
    (∀ i j x, F'.E B g R r' i j x = (h i)⁻¹ (F.E B g R r i j (h j x))) ∧
    ((∀ i x, S₀.d ((h i)⁻¹ x) = ρ i (S₀.d x)) → (∀ i σ, S₀.Q (ρ i σ) = (h i)⁻¹ (S₀.Q σ)) →
      (∀ i j, S₀.d (r' i j (S₀.Q (F'.σ j))) = ρ i (S₀.d (r i j (S₀.Q (F.σ j))))) ∧
      ∀ i, F'.out B S₀ g R r' i = (h i)⁻¹ (F.out B S₀ g R r i))

-- assumes hB : IsLogChart B
theorem associated_bundle_spin {e : Fin 3 → J} (he : IsFrame e) (h : ι → F4)
    (hh : ∀ i a, h i (e a) = e a) :
    (∀ (F : Fields ι (Eoff e)) (i : ι),
      (F.move (fun i => (h i)⁻¹) (fun i => offAct (inv_fix (hh i)))).out B (strictInterface he) g R
        (fun i j => (h i)⁻¹ * r i j * h j) i = (h i)⁻¹ (F.out B (strictInterface he) g R r i)) ∧
    ∀ (a : Fin 3) (F : Fields ι (Jh (e a))) (i : ι),
      (F.move (fun i => (h i)⁻¹) (fun i => viewAct he (inv_fix (hh i)) a)).out B
        (peirceInterface he a) g R (fun i j => (h i)⁻¹ * r i j * h j) i =
          (h i)⁻¹ (F.out B (peirceInterface he a) g R r i)
```

## Lemma 7.3 (Holonomy typing)

If all edge maps lie in `Str₊(J)`, then so does the triangle loop `H`, and `H ∈ F₄` if and only if `H e = e`.

```lean
-- Boundary.lean
noncomputable def loop {ι : Type*} (T : ι → ι → J ≃ₗ[ℝ] J) (i j k : ι) : J ≃ₗ[ℝ] J :=
  T i j * T j k * (T i k)⁻¹

theorem holonomy_typing {ι : Type*} (T : ι → ι → J ≃ₗ[ℝ] J) (hT : ∀ i j, T i j ∈ StrP)
    (i j k : ι) : loop T i j k ∈ StrP ∧ (loop T i j k ∈ F4 ↔ loop T i j k 1 = 1)
```

## Section 7.2, the two readouts of the triangle branch

Compact-only: `U_ij = exp(c₅₂ B₅₂^iso Π₅₂ Θ_ij)` lies in `F₄`, and so do the loops `U_ij U_jk U_ik⁻¹`; on a logarithm chart their logarithm is a derivation. The role-complete loop agrees with this one when `U_jj = I`. Full readout: `Z ∈ str(J)` is `a I + L_x + D` with `D = ½ (Z - Z*)`, `S = ½ (Z + Z*)`, `a = tr Z / 27`, `x = S e - a e`.

```lean
-- Readout.lean
noncomputable def rotEdge (c52 : ℝ) (θ : V ⊗[ℝ] V) : J →L[ℝ] J :=
  exp (c52 • toC (Biso52 (projR 2 θ)))

theorem compact_readout {ι : Type*} {B : Set (J →L[ℝ] J)} (hB : IsLogChart B) (c52 : ℝ)
    (Θ : ι → ι → V ⊗[ℝ] V) :
    ∃ U : ι → ι → F4, (∀ i j, F4.toCLM (U i j) = rotEdge c52 (Θ i j)) ∧
      (∀ i j k, (∃ Z ∈ B, exp Z = F4.toCLM (U i j * U j k * (U i k)⁻¹)) →
        logF B (U i j * U j k * (U i k)⁻¹) ∈ derC ∧
          exp (logF B (U i j * U j k * (U i k)⁻¹)) = F4.toCLM (U i j * U j k * (U i k)⁻¹)) ∧
      ∀ i j k, U i j * (U j j)⁻¹ * U j k * (U i k)⁻¹ = U i j * U j k * (U i k)⁻¹ ↔ U j j = 1

theorem structure_readout {Z : Module.End ℝ J} (hZ : Z ∈ strJ) :
    let D := (1 / 2 : ℝ) • (Z - adjoint Z)
    let S := (1 / 2 : ℝ) • (Z + adjoint Z)
    let a := 1 / 27 * LinearMap.trace ℝ J Z
    let x := S 1 - a • (1 : J)
    D ∈ DerJ ∧ S = L (S 1) ∧ x ∈ V ∧ Z = a • LinearMap.id + L x + D ∧
      (∀ y : J, LinearMap.trace ℝ J (L y) = 9 * tr y) ∧ LinearMap.trace ℝ J D = 0
```

## Proposition 7.4 (The boundary spectrum is 10 | 16 | 1)

For `q = diag(λ₁, λ₂, ε)` the operator `P(q^{1/2})` has the eigenvalues `λ₁, λ₂, √(λ₁λ₂)` (8 times) on the face, `√(λ₁ε), √(λ₂ε)` (8 times each) on the transverse block, and `ε`. The determinant is `N(q)⁹`, and `det A(q, K) = N(q)⁹ N(K)⁹ = e^{27δ}`; the condition number is `max(λ₁, λ₂)/ε`.

```lean
-- Boundary.lean
-- assumes he : IsFrame e
theorem boundary_spectrum {l1 l2 ε : ℝ} (h1 : 0 < l1) (h2 : 0 < l2) (hε : 0 < ε) :
    let q := l1 • e 0 + l2 • e 1 + ε • e 2
    q ∈ Om ∧ (P (sqrtJ q)).charpoly =
        ((X - C l1) * (X - C l2) * (X - C √(l1 * l2)) ^ 8) *
          ((X - C √(l1 * ε)) ^ 8 * (X - C √(l2 * ε)) ^ 8) * (X - C ε) ∧
      LinearMap.det (P (sqrtJ q)) = (l1 * l2 * ε) ^ 9 ∧ nrm q = l1 * l2 * ε

-- assumes he : IsFrame e
theorem boundary_blocks {l1 l2 ε : ℝ} (h1 : 0 < l1) (h2 : 0 < l2) (hε : 0 < ε) :
    let A := P (sqrtJ (l1 • e 0 + l2 • e 1 + ε • e 2))
    (A (e 0) = l1 • e 0 ∧ A (e 1) = l2 • e 1 ∧ A (e 2) = ε • e 2) ∧
    ((∀ x ∈ Jh (e 0) ⊓ Jh (e 1), A x = √(l1 * l2) • x) ∧
      (∀ x ∈ Jh (e 0) ⊓ Jh (e 2), A x = √(l1 * ε) • x) ∧
      ∀ x ∈ Jh (e 1) ⊓ Jh (e 2), A x = √(l2 * ε) • x) ∧
    (J0 (e 2) = Submodule.span ℝ {e 0} ⊔ Submodule.span ℝ {e 1} ⊔ Jh (e 0) ⊓ Jh (e 1) ∧
      Module.finrank ℝ (J0 (e 2)) = 10) ∧
    (Jh (e 2) = Jh (e 0) ⊓ Jh (e 2) ⊔ Jh (e 1) ⊓ Jh (e 2) ∧ Module.finrank ℝ (Jh (e 2)) = 16) ∧
    J1 (e 2) = Submodule.span ℝ {e 2} ∧ Module.finrank ℝ (J1 (e 2)) = 1

noncomputable def condNum (A : J ≃ₗ[ℝ] J) : ℝ :=
  ‖toC A.toLinearMap‖ * ‖toC A⁻¹.toLinearMap‖

-- assumes he : IsFrame e
theorem boundary_cond {l1 l2 ε : ℝ} (hε : 0 < ε) (h : ε < min l1 l2)
    (hq : l1 • e 0 + l2 • e 1 + ε • e 2 ∈ Om) :
    condNum (PsE _ hq) = max l1 l2 / ε

theorem det_pair {q K : J} (hq : q ∈ Om) (hK : K ∈ Om) :
    LinearMap.det (P (sqrtJ q) * P (sqrtJ K)) = nrm q ^ 9 * nrm K ^ 9 ∧
      nrm q ^ 9 * nrm K ^ 9 = Real.exp (27 * dil q K)
```

## Proposition 7.6 (The carrier loss and the holonomy loss are the same module)

`J / B_c ≅ J_{1/2}(p)` and `f₄ / so(9)` are the same irreducible module of dimension `16 = 27 - 11 = 52 - 36`.

```lean
-- Boundary.lean
theorem common_spinor {p : J} (hp : IsPrimitive p) :
    (Module.finrank ℝ (liftB (1 - p)) = 11 ∧ Module.finrank ℝ J = 27 ∧
      IsCompl (liftB (1 - p)) (Jh p) ∧ Module.finrank ℝ (Jh p) = 27 - 11) ∧
    (Module.finrank ℝ (derStab p) = 36 ∧ Module.finrank ℝ DerJ = 52 ∧
      IsCompl (derStab p).toSubmodule (derHalf p) ∧ Module.finrank ℝ (derHalf p) = 52 - 36) ∧
    (∃ Φ : Jh p ≃ₗ[ℝ] derHalf p, (∀ z, (Φ z : DerJ) = brD p z) ∧
      (∀ g ∈ stF p, ∀ z : Jh p, ∃ h : g z ∈ Jh p, ∀ x,
        (Φ ⟨g z, h⟩ : DerJ).1 x = g ((Φ z : DerJ).1 (g⁻¹ x))) ∧
      ∀ D ∈ derStab p, ∀ z : Jh p, ∃ h : D.1 z ∈ Jh p, (Φ ⟨D.1 z, h⟩ : DerJ) = ⁅D, (Φ z : DerJ)⁆) ∧
    ∀ U ≤ Jh p, (∀ D ∈ derStab p, ∀ z ∈ U, D.1 z ∈ U) → U = ⊥ ∨ U = Jh p
```

## Section 8.2, the minimal receiver-aggregate profile

For `K_i = Σ α_ij κ_j`, `M_i = Σ α_ij a_j κ_j` and `M̂_i = P(K_i^{-1/2}) M_i` the residue `R_i = (𝒰(q_i, K_i) - I) M̂_i` is `Σ a_j (E_j - Ê_j)`, the difference of the receiver-normalized and the context-normalized routed output. It vanishes when `q_i` and `K_i` share a Jordan frame.

```lean
-- Profile.lean
theorem minimal_profile {ι : Type*} [Fintype ι] [Nonempty ι] {q : J} (hq : q ∈ Om) {κ : ι → J}
    (hκ : ∀ j, κ j ∈ Om) {α : ι → ℝ} (hα : ∀ j, 0 < α j) (a : ι → ℝ) :
    let K := ∑ j, α j • κ j
    let M := ∑ j, (α j * a j) • κ j
    let Mhat := P (invJ (sqrtJ K)) M
    let S := P (sqrtJ q) K
    let E := fun j => P (invJ (sqrtJ S)) (P (sqrtJ q) (α j • κ j))
    let Ehat := fun j => P (invJ (sqrtJ K)) (α j • κ j)
    ∑ j, a j • E j = Uc q K Mhat ∧ ∑ j, a j • Ehat j = Mhat ∧
      Uc q K Mhat - Mhat = ∑ j, a j • (E j - Ehat j) ∧
      ((∃ (e : Fin 3 → J) (l m : Fin 3 → ℝ), IsFrame e ∧ q = ∑ i, l i • e i ∧
        K = ∑ i, m i • e i) → Uc q K Mhat - Mhat = 0)
```

## Construction 10.1 (The jet extension)

`Ĝ = F₄ ⋉ (𝓑₂₇₃ ⊕ 𝓑₃₂₄)` with `(g, B)(h, C) = (gh, B + g C g⁻¹)`, and the faithful representation `(g, B) ↦ [[g, Bg], [0, g]]` on `V ⊕ V`, in which the block of `B` is nilpotent of square zero.

```lean
-- JetExtension.lean
noncomputable def retMap (i : Fin 5) : (R i).toSubmodule →ₗ[ℝ] Module.End ℝ V where
  toFun θ := { toFun := fun z => AR i (θ ⊗ₜ z)
               map_add' := fun x y => by rw [tmul_add, map_add]
               map_smul' := fun r x => by rw [tmul_smul, map_smul]; rfl }
  map_add' θ η := LinearMap.ext fun z => by
    change AR i ((θ + η) ⊗ₜ z) = AR i (θ ⊗ₜ z) + AR i (η ⊗ₜ z)
    rw [add_tmul, map_add]
  map_smul' r θ := LinearMap.ext fun z => by
    change AR i ((r • θ) ⊗ₜ z) = r • AR i (θ ⊗ₜ z)
    rw [← TensorProduct.smul_tmul', map_smul]

noncomputable def calB (i : Fin 5) : Submodule ℝ (Module.End ℝ V) := LinearMap.range (retMap i)

noncomputable def calBoff : Submodule ℝ (Module.End ℝ V) := calB 3 ⊔ calB 4

theorem calB_props :
    (∀ (g : F4) i, ∀ A ∈ calB i, conjV g A ∈ calB i) ∧
    (∀ g : F4, ∀ A ∈ calBoff, conjV g A ∈ calBoff) ∧
    (∀ i, Function.Injective (retMap i)) ∧ Disjoint (calB 3) (calB 4) ∧
    Module.finrank ℝ (calB 3) = 273 ∧ Module.finrank ℝ (calB 4) = 324 ∧
    Module.finrank ℝ calBoff = 597

noncomputable def conjB (g : F4) : calBoff ≃+ calBoff where
  toFun A := ⟨conjV g A, calB_props.2.1 g A A.2⟩
  invFun A := ⟨conjV g⁻¹ A, calB_props.2.1 g⁻¹ A A.2⟩
  left_inv A := Subtype.ext <| LinearMap.ext fun x => by
    change F4.onV g⁻¹ (F4.onV g (A.1 (F4.onV g⁻¹ (F4.onV g⁻¹⁻¹ x)))) = A.1 x
    rw [inv_inv, F4.onV_inv_apply, F4.onV_inv_apply]
  right_inv A := Subtype.ext <| LinearMap.ext fun x => by
    change F4.onV g (F4.onV g⁻¹ (A.1 (F4.onV g⁻¹⁻¹ (F4.onV g⁻¹ x)))) = A.1 x
    rw [inv_inv, F4.onV_apply_inv, F4.onV_apply_inv]
  map_add' A B := Subtype.ext (map_add (conjV g) A.1 B.1)

noncomputable def actB : F4 →* MulAut (Multiplicative calBoff) where
  toFun g := AddEquiv.toMultiplicative (conjB g)
  map_one' := MulEquiv.ext fun _ => Subtype.ext <| LinearMap.ext fun _ => rfl
  map_mul' _ _ := MulEquiv.ext fun _ => Subtype.ext <| LinearMap.ext fun _ => rfl

abbrev Ghat : Type := Multiplicative calBoff ⋊[actB] F4

def Ghat.mk (g : F4) (A : calBoff) : Ghat := ⟨Multiplicative.ofAdd A, g⟩

noncomputable def blockMat (g : F4) (A : Module.End ℝ V) : Module.End ℝ (V × V) :=
  LinearMap.prod
    ((F4.onV g).toLinearEquiv.toLinearMap ∘ₗ LinearMap.fst ℝ V V +
      A ∘ₗ (F4.onV g).toLinearEquiv.toLinearMap ∘ₗ LinearMap.snd ℝ V V)
    ((F4.onV g).toLinearEquiv.toLinearMap ∘ₗ LinearMap.snd ℝ V V)

lemma blockMat_apply (g : F4) (A : Module.End ℝ V) (x y : V) :
    blockMat g A (x, y) = (F4.onV g x + A (F4.onV g y), F4.onV g y)

noncomputable def shear (A : Module.End ℝ V) : Module.End ℝ (V × V) :=
  LinearMap.inl ℝ V V ∘ₗ A ∘ₗ LinearMap.snd ℝ V V

theorem jet_extension :
    (∀ (g h : F4) (A C : calBoff), Ghat.mk g A * Ghat.mk h C = Ghat.mk (g * h) (A + conjB g C)) ∧
    (∃ ρ : Ghat →* Module.End ℝ (V × V), Function.Injective ρ ∧
      ∀ (g : F4) (A : calBoff), ρ (Ghat.mk g A) = blockMat g A) ∧
    ∀ A : calBoff, IsNilpotent (shear A) ∧ shear A * shear A = 0 ∧
      blockMat 1 A = 1 + shear A ∧
      LinearMap.toContinuousLinearMap (blockMat 1 A.1) =
        NormedSpace.exp (LinearMap.toContinuousLinearMap (shear A.1))
```

## Construction 10.2 (The oriented triangle lift)

The ordered path tensor `Ξ_ijk = Π_V d_ij ⊗ Π_V T_ij d_jk`, with `d_ij = T_ij u_j - u_i`, decomposes into the five channels, and `β(Π₂₇₃ Ξ) = 0`: this component is the part of the oriented path area that the moment map forgets.

```lean
-- Readout.lean
noncomputable def edgeDiff {ι : Type*} (T : ι → ι → Module.End ℝ J) (u : ι → J) (i j : ι) : J :=
  T i j (u j) - u i

noncomputable def pathTensor {ι : Type*} (T : ι → ι → Module.End ℝ J) (u : ι → J) (i j k : ι) :
    V ⊗[ℝ] V :=
  pi0 (edgeDiff T u i j) ⊗ₜ pi0 (T i j (edgeDiff T u j k))

theorem triangle_lift :
    (∀ {ι : Type*} (T : ι → ι → Module.End ℝ J) (u : ι → J) (i j k : ι),
      (∑ a, Pr a (pathTensor T u i j k) = pathTensor T u i j k) ∧
      (∀ a, Pr a (pathTensor T u i j k) ∈ (R a).toSubmodule) ∧
      brT (Pr 3 (pathTensor T u i j k)) = 0 ∧
      brT (pathTensor T u i j k) = brT (Pr 2 (pathTensor T u i j k))) ∧
    (R 3).toSubmodule = Alt2V ⊓ LinearMap.ker brT ∧
    ∃ u : Fin 3 → J, Pr 3 (pathTensor (fun _ _ => LinearMap.id) u 0 1 2) ≠ 0
```

## Proposition A.1 (1), the Jacobian of the Gibbs chart

For `x = Σ λ_i c_i`, `w_i = e^{λ_i}/Σ e^{λ_k}` and the logarithmic mean `L`: `det (DΓ(x)|V) = 3 w₁w₂w₃ (L(w₁, w₂) L(w₁, w₃) L(w₂, w₃))⁸`.

```lean
-- JordanInstance.lean
noncomputable instance instEJ : GibbsChart.EuclideanJordan J where
  L := L
  e := 1
  comm' := mul_comm
  one' := one_mul
  jordan' x y := by
    change x * ((x * x) * y) = (x * x) * (x * y)
    rw [mul_comm (x * x) y, ← jordan_identity, mul_comm (x * y)]
  symm' := inner_mul_left

def frameOf {c : Fin 3 → J} (hc : IsFrame c) : GibbsChart.Frame J (Fin 3) where
  c := c
  prim i := ⟨(hc.prim i).1, (hc.prim i).2.1, (hc.prim i).2.2⟩
  orth := hc.orth
  sum_eq := hc.sum

lemma transporter_eq {q K : J} (hq : q ∈ Om) (hK : K ∈ Om) (x : J) :
    GibbsChart.transporter q K x = Uc q K x
```

```lean
-- Shortcuts.lean
noncomputable def gam (x : J) : J := (tr (expJ x))⁻¹ • expJ x

noncomputable def gamD (x : J) : V →ₗ[ℝ] V :=
  (fderiv ℝ gam x).toLinearMap.restrict fun h _ => mem_V.2 (tr_fderiv_gam x h)

noncomputable def logMean (u v : ℝ) : ℝ :=
  if u = v then u else (u - v) / (Real.log u - Real.log v)

-- assumes hc : IsFrame c
theorem gibbs_chart_jacobian (l w : Fin 3 → ℝ)
    (hw : ∀ i, w i = Real.exp (l i) / ∑ k, Real.exp (l k)) :
    LinearMap.det (gamD (∑ i, l i • c i)) =
      3 * (w 0 * w 1 * w 2) *
        (logMean (w 0) (w 1) * logMean (w 0) (w 2) * logMean (w 1) (w 2)) ^ 8
```

## Proposition A.1 (2), the polar derivative at the unit

`D_q 𝒰(e, K)[h] = Σ_{i<j} 4 [L_{z_ij}, L_{c_i}]` with `z_ij = ½ tanh((log κ_i - log κ_j)/4) h_ij`. The kernel on `E_off` is the sum of the `J_ij` with `κ_i = κ_j`, and the rank is 0, 16 or 24. For distinct `κ_i` the product of the 24 singular values is `3¹² ∏ |tanh((log κ_i - log κ_j)/4)|⁸`. The last two theorems are on its behaviour near a collision.

```lean
-- Shortcuts.lean
noncomputable def Jij (c : Fin 3 → J) (i j : Fin 3) : Submodule ℝ J := Jh (c i) ⊓ Jh (c j)

-- assumes hc : IsFrame c
theorem finrank_Jij {i j : Fin 3} (hij : i ≠ j) : finrank ℝ (Jij c i j) = 8

noncomputable def dUc (K : J) : J →L[ℝ] J →L[ℝ] J := fderiv ℝ (fun q => F4.toCLM (Uc q K)) 1

noncomputable def gain (a b : ℝ) : ℝ := 1 / 2 * Real.tanh ((Real.log a - Real.log b) / 4)

-- assumes hc : IsFrame c; hk : ∀ (i : Fin 3), 0 < k i
theorem polar_derivative_unit :
    HasFDerivAt (fun q => F4.toCLM (Uc q (∑ i, k i • c i))) (dUc (∑ i, k i • c i)) 1 ∧
    (∀ a : Fin 3 → ℝ, dUc (∑ i, k i • c i) (∑ i, a i • c i) = 0) ∧
    ∀ h : Fin 3 → Fin 3 → J, (∀ i j, i < j → h i j ∈ Jij c i j) →
      dUc (∑ i, k i • c i) (h 0 1 + h 0 2 + h 1 2) =
        (4 : ℝ) • toC (br (gain (k 0) (k 1) • h 0 1) (c 0)) +
        (4 : ℝ) • toC (br (gain (k 0) (k 2) • h 0 2) (c 0)) +
        (4 : ℝ) • toC (br (gain (k 1) (k 2) • h 1 2) (c 1))

-- assumes hc : IsFrame c; hk : ∀ (i : Fin 3), 0 < k i
theorem polar_kernel_rank :
    LinearMap.ker (dUc (∑ i, k i • c i)).toLinearMap ⊓ Eoff c =
      ⨆ p : {p : Pr3 // k p.1.1 = k p.1.2}, Jij c p.1.1.1 p.1.1.2 ∧
    (Eoff c).map (dUc (∑ i, k i • c i)).toLinearMap =
      LinearMap.range (dUc (∑ i, k i • c i)).toLinearMap ∧
    finrank ℝ (LinearMap.range (dUc (∑ i, k i • c i)).toLinearMap) =
      8 * (univ.filter fun p : Pr3 => k p.1.1 ≠ k p.1.2).card ∧
    (k 0 = k 1 → k 1 = k 2 →
      finrank ℝ (LinearMap.range (dUc (∑ i, k i • c i)).toLinearMap) = 0) ∧
    ((∃ i j l : Fin 3, i ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k i = k j ∧ k l ≠ k i) →
      finrank ℝ (LinearMap.range (dUc (∑ i, k i • c i)).toLinearMap) = 16) ∧
    (Function.Injective k →
      finrank ℝ (LinearMap.range (dUc (∑ i, k i • c i)).toLinearMap) = 24) ∧
    finrank ℝ (LinearMap.range (dUc (∑ i, k i • c i)).toLinearMap) ∈ ({0, 16, 24} : Set ℕ)

noncomputable def hsMap : (J →L[ℝ] J) →ₗ[ℝ] PiLp 2 fun _ : Fin (finrank ℝ J) => J where
  toFun A := WithLp.toLp 2 fun i => A (stdOrthonormalBasis ℝ J i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma inner_hsMap (A B : J →L[ℝ] J) :
    ⟪hsMap A, hsMap B⟫ = LinearMap.trace ℝ J (adjoint A.toLinearMap ∘ₗ B.toLinearMap)

noncomputable def polarOff (c : Fin 3 → J) (K : J) :
    Eoff c →ₗ[ℝ] PiLp 2 fun _ : Fin (finrank ℝ J) => J :=
  hsMap ∘ₗ (dUc K).toLinearMap ∘ₗ (Eoff c).subtype

theorem polar_singular_vectors (hc : IsFrame c) (hk : ∀ i, 0 < k i) :
    ∃ b : OrthonormalBasis (Pr3 × Fin 8) ℝ (Eoff c), (∀ x, (b x : J) ∈ Jij c x.1.1.1 x.1.1.2) ∧
      ∀ x y, LinearMap.trace ℝ J (adjoint (dUc (∑ i, k i • c i) (b x)).toLinearMap ∘ₗ
        (dUc (∑ i, k i • c i) (b y)).toLinearMap) =
        if x = y then
          (√3 * |Real.tanh ((Real.log (k x.1.1.1) - Real.log (k x.1.1.2)) / 4)|) ^ 2
        else 0

theorem polar_jacobian (hc : IsFrame c) (hk : ∀ i, 0 < k i) :
    ∏ i ∈ range 24, (polarOff c (∑ i, k i • c i)).singularValues i =
      3 ^ 12 * ∏ p : Pr3, |Real.tanh ((Real.log (k p.1.1) - Real.log (k p.1.2)) / 4)| ^ 8 ∧
    (Function.Injective k →
      ∀ i < 24, 0 < (polarOff c (∑ i, k i • c i)).singularValues i)

noncomputable def tanhc (y : ℝ) : ℝ := dslope Real.tanh 0 y

lemma tanhc_props : Continuous tanhc ∧ tanhc 0 = 1 ∧ ∀ y, y ≠ 0 → 0 < tanhc y ∧ tanhc y < 1

theorem polar_jacobian_discriminant (k : Fin 3 → ℝ) :
    3 ^ 12 * ∏ p : Pr3, |Real.tanh ((Real.log (k p.1.1) - Real.log (k p.1.2)) / 4)| ^ 8 =
      3 ^ 12 / 4 ^ 24 * |∏ p : Pr3, (Real.log (k p.1.1) - Real.log (k p.1.2))| ^ 8 *
        ∏ p : Pr3, tanhc ((Real.log (k p.1.1) - Real.log (k p.1.2)) / 4) ^ 8

theorem polar_jacobian_collision {k0 : Fin 3 → ℝ} (h0 : ∀ i, 0 < k0 i) :
    Filter.Tendsto (fun k : Fin 3 → ℝ =>
        (3 ^ 12 * ∏ p : Pr3, |Real.tanh ((Real.log (k p.1.1) - Real.log (k p.1.2)) / 4)| ^ 8) /
          (3 ^ 12 / 4 ^ 24 * |∏ p : Pr3, (Real.log (k p.1.1) - Real.log (k p.1.2))| ^ 8))
      (𝓝[{k | (∀ i, 0 < k i) ∧ Function.Injective k}] k0)
      (𝓝 (∏ p : Pr3, tanhc ((Real.log (k0 p.1.1) - Real.log (k0 p.1.2)) / 4) ^ 8)) ∧
    (∏ p : Pr3, tanhc ((Real.log (k0 p.1.1) - Real.log (k0 p.1.2)) / 4) ^ 8 = 1 ↔
      k0 0 = k0 1 ∧ k0 1 = k0 2)
```

## Proposition A.1 (3), the rank-two exchange

For `z ∈ J_ij` with `⟨z, z⟩ = 2` and `D = 4 [L_z, L_{c_i}]`: `e^{tD} c_i = s/2 + (cos 2t/2) a + (sin 2t/2) z`, `e^{tD} c_j = s/2 - (cos 2t/2) a - (sin 2t/2) z`, with `a = c_i - c_j`, `s = c_i + c_j`; at `t = π/2` the two idempotents are exchanged.

```lean
-- Shortcuts.lean
theorem rank_two_exchange {c : Fin 3 → J} (hc : IsFrame c) {i j : Fin 3} (hij : i ≠ j) {z : J}
    (hz : z ∈ Jij c i j) (hn : ⟪z, z⟫ = 2) :
    let D : Module.End ℝ J := (4 : ℝ) • br z (c i)
    let s := c i + c j
    let a := c i - c j
    D ∈ DerJ ∧
    (∀ t : ℝ, NormedSpace.exp (t • toC D) (c i) =
      (1 / 2 : ℝ) • s + (Real.cos (2 * t) / 2) • a + (Real.sin (2 * t) / 2) • z) ∧
    (∀ t : ℝ, NormedSpace.exp (t • toC D) (c j) =
      (1 / 2 : ℝ) • s - (Real.cos (2 * t) / 2) • a - (Real.sin (2 * t) / 2) • z) ∧
    (∀ t : ℝ, ∀ l, l ≠ i → l ≠ j → NormedSpace.exp (t • toC D) (c l) = c l) ∧
    NormedSpace.exp ((Real.pi / 2) • toC D) (c i) = c j ∧
    NormedSpace.exp ((Real.pi / 2) • toC D) (c j) = c i
```

## Proposition A.1 (5), the quartic compact correction

`K(ε) = ε²/2 C - ε⁴/24 ([X,[X,C]] + 3[Y,[X,C]] + [Y,[Y,C]]) + O(ε⁶)` with `C = [X, Y]`, for the local Cartan decomposition `e^{εX} e^{εY} = e^{Π} e^{K}`; the odd orders vanish. (Part (4) is Proposition 2.14, `effects` in `AlbertPairChannels`.)

```lean
-- Quartic.lean
def quarticBr (X Y : 𝔸) : 𝔸 :=
  ⁅X, ⁅X, ⁅X, Y⁆⁆⁆ + (3 : ℝ) • ⁅Y, ⁅X, ⁅X, Y⁆⁆⁆ + ⁅Y, ⁅Y, ⁅X, Y⁆⁆⁆

noncomputable def quarticPoly (X Y : 𝔸) (t : ℝ) : 𝔸 :=
  (t ^ 2 / 2) • ⁅X, Y⁆ - (t ^ 4 / 24) • quarticBr X Y

-- assumes [CompleteSpace 𝔸]
theorem quartic_term {X Y : 𝔸} {Q K : ℝ → 𝔸} (hQ : AnalyticAt ℝ Q 0) (hK : AnalyticAt ℝ K 0)
    (hQ0 : Q 0 = 0) (hK0 : K 0 = 0) (hQo : ∀ᶠ t in 𝓝 0, Q (-t) = -Q t)
    (hKe : ∀ᶠ t in 𝓝 0, K (-t) = K t)
    (h : ∀ᶠ t in 𝓝 0, exp (t • X) * exp (t • Y) = exp (Q t) * exp (K t)) :
    (fun t => K t - quarticPoly X Y t) =O[𝓝 0] fun t => t ^ 6

-- assumes [CompleteSpace 𝔸]
theorem quartic_compact {θ : 𝔸 →L[ℝ] 𝔸} (hθ : ∀ Z, θ (θ Z) = Z) (Θ : 𝔸ˣ →* 𝔸ˣ)
    (hΘ : ∀ Z, Θ (expU Z) = expU (θ Z)) {X Y : 𝔸} (hX : θ X = -X) (hY : θ Y = -Y) :
    (∃ Q K : ℝ → 𝔸, ContinuousAt Q 0 ∧ ContinuousAt K 0 ∧ Q 0 = 0 ∧ K 0 = 0 ∧
      (∀ t, θ (Q t) = -Q t) ∧ (∀ t, θ (K t) = K t) ∧
      ∀ᶠ t in 𝓝 0, exp (t • X) * exp (t • Y) = exp (Q t) * exp (K t)) ∧
    ∀ Q K : ℝ → 𝔸, ContinuousAt Q 0 → ContinuousAt K 0 → Q 0 = 0 → K 0 = 0 →
      (∀ᶠ t in 𝓝 0, θ (Q t) = -Q t) → (∀ᶠ t in 𝓝 0, θ (K t) = K t) →
      (∀ᶠ t in 𝓝 0, exp (t • X) * exp (t • Y) = exp (Q t) * exp (K t)) →
      ((fun t => K t - quarticPoly X Y t) =O[𝓝 0] fun t => t ^ 6) ∧
      (∀ᶠ t in 𝓝 0, exp ((2 : ℝ) • Q t) = exp (t • X) * exp ((2 * t) • Y) * exp (t • X)) ∧
      ∀ᶠ t in 𝓝 0, exp (K t) = exp (-Q t) * exp (t • X) * exp (t • Y)

theorem quartic_log {B : Set (J →L[ℝ] J)} (hB : IsLogChart B) (u v : J) :
    (fun t : ℝ => logF B (Uc (expJ (t • u)) (expJ (t • v))) -
      quarticPoly (toC (L u)) (toC (L v)) t) =O[𝓝 0] fun t => t ^ 6
```

## Lemma A.2 (Edge convention)

`[L_z, L_{c_k}] = 0` for `z ∈ J_ij` and the third index `k`, so `[L_z, L_{c_j}] = -[L_z, L_{c_i}]`. Replacing `c_i` by `c_j` in Proposition A.1 (2) negates the derivative, and its relative residual is 2 when the derivative is not zero.

```lean
-- Peirce.lean
theorem br_third (he : IsFrame e) {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    {z : J} (hi : z ∈ Jh (e i)) (hj : z ∈ Jh (e j)) : br z (e k) = 0

theorem edge_convention (he : IsFrame e) {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    {z : J} (hi : z ∈ Jh (e i)) (hj : z ∈ Jh (e j)) :
    br z (e k) = 0 ∧ br z (e j) = -br z (e i)

noncomputable def edgeDer (e : Fin 3 → J) (z : Fin 3 → J) (s : Fin 3) : Module.End ℝ J :=
  ∑ k, (4 : ℝ) • br (z k) (e (k + s))

theorem edge_convention_residual (he : IsFrame e) (z : Fin 3 → J)
    (h1 : ∀ k, z k ∈ Jh (e (k + 1))) (h2 : ∀ k, z k ∈ Jh (e (k + 2))) :
    edgeDer e z 2 = -edgeDer e z 1 ∧
      ∀ p : Seminorm ℝ (Module.End ℝ J), p (edgeDer e z 1) ≠ 0 →
        p (edgeDer e z 1 - edgeDer e z 2) / p (edgeDer e z 1) = 2
```
