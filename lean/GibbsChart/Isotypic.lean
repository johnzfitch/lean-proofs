/-
"Softmax Beyond the Simplex": the isotypic decomposition of an arbitrary carrier, which Proposition
7.7 starts from, and the last clause of Proposition 7.5, on the orbits of the primitive idempotents.

`exists_isotypic` groups the simple ideals of `J` by isomorphism. For the orbits, an automorphism
maps every simple ideal onto a simple ideal (`JIso.map_single`). Conversely an isomorphism between
two of the ideals extends to an automorphism of `J` that exchanges them, and within a simple ideal
the primitive idempotents form one orbit.
-/
import GibbsChart.Frameless
import GibbsChart.Ideals

namespace GibbsChart

open scoped InnerProductSpace
open Finset

/-! ### The isotypic decomposition -/

section Decomposition

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordan J]
  [FiniteDimensional ℝ J] [TraceForm J]

/-- The isotypic decomposition: every Euclidean Jordan algebra is isomorphic to
`⨁_a K_a^{⊕ m_a}` with `m_a ≥ 1` and pairwise nonisomorphic simple algebras `K_a`, which are
ideals `V_1(z_a)` of `J`. -/
theorem exists_isotypic : ∃ (s : ℕ) (m : Fin s → ℕ) (z : Fin s → J)
    (hz : ∀ a, IsCentralIdem (z a)), (∀ a, 0 < m a) ∧ (∀ a, IsSimple (Face (hz a).idem)) ∧
      (∀ a b, Nonempty (JIso (Face (hz a).idem) (Face (hz b).idem)) → a = b) ∧
      Nonempty (JIso J (PiLp 2 fun p : Σ a, Fin (m a) => Face (hz p.1).idem)) := by
  classical
  obtain ⟨n, ⟨D⟩⟩ := exists_simpleDecomp (J := J)
  let hs : Setoid (Fin n) :=
    { r := fun a b => Nonempty (JIso (Face (D.central a).idem) (Face (D.central b).idem))
      iseqv := ⟨fun _ => ⟨JIso.refl _⟩, fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩ }
  let u := (Fintype.equivFin (Quotient hs)).symm
  let q : Fin n → Fin (Fintype.card (Quotient hs)) := fun b => u.symm ⟦b⟧
  let rep : Fin (Fintype.card (Quotient hs)) → Fin n := fun a => (u a).out
  have hrep : ∀ a, q (rep a) = a := fun a => by
    change u.symm ⟦(u a).out⟧ = a
    rw [Quotient.out_eq, Equiv.symm_apply_apply]
  have hq : ∀ b, Nonempty (JIso (Face (D.central b).idem) (Face (D.central (rep (q b))).idem)) :=
    fun b => by
      have h : (⟦b⟧ : Quotient hs) = ⟦rep (q b)⟧ := u.symm.injective (hrep (q b)).symm
      exact Quotient.exact h
  let τ : Fin n ≃ Σ a, Fin (Fintype.card {b // q b = a}) :=
    (Equiv.sigmaFiberEquiv q).symm.trans (Equiv.sigmaCongrRight fun _ => Fintype.equivFin _)
  refine ⟨_, fun a => Fintype.card {b // q b = a}, fun a => D.z (rep a),
    fun a => D.central (rep a), fun a => Fintype.card_pos_iff.2 ⟨⟨rep a, hrep a⟩⟩,
    fun a => D.simple _, fun a b h => ?_, ⟨D.iso.trans (JIso.piCongr τ fun b => (hq b).some)⟩⟩
  rw [← hrep a, ← hrep b]
  exact congrArg u.symm (Quotient.sound h)

/-- The conjugation of automorphisms by an isomorphism. -/
def JIso.autCongr {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [EuclideanJordan K]
    (φ : JIso J K) : JAut J ≃* JAut K where
  toFun g := (φ.symm.trans ((JIso.ofAut g).trans φ)).toAut
  invFun g := (φ.trans ((JIso.ofAut g).trans φ.symm)).toAut
  left_inv g := Subtype.ext (LinearEquiv.ext fun x => by
    change φ.symm.1 (φ.1 (g.1 (φ.symm.1 (φ.1 x)))) = g.1 x
    rw [φ.symm_apply_apply, φ.symm_apply_apply])
  right_inv g := Subtype.ext (LinearEquiv.ext fun x => by
    change φ.1 (φ.symm.1 (g.1 (φ.1 (φ.symm.1 x)))) = g.1 x
    rw [φ.apply_symm_apply, φ.apply_symm_apply])
  map_mul' g h := Subtype.ext (LinearEquiv.ext fun x => by
    change φ.1 (g.1 (h.1 (φ.symm.1 x))) = φ.1 (g.1 (φ.symm.1 (φ.1 (h.1 (φ.symm.1 x)))))
    rw [φ.symm_apply_apply])

omit [FiniteDimensional ℝ J] [TraceForm J] in
lemma JIso.autCongr_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [EuclideanJordan K] (φ : JIso J K) (g : JAut J) (y : K) :
    (φ.autCongr g).1 y = φ.1 (g.1 (φ.symm.1 y)) := rfl

/-- Proposition 7.5, the last clause: the orbits of the primitive idempotents of an arbitrary
carrier are indexed by the isomorphism classes of its simple ideals. Every primitive idempotent lies
in exactly one of the simple ideals `V_1(z_a)`, every ideal contains one, and two of them, in the
ideals `a` and `b`, are conjugate under `Aut(J)` exactly when these two ideals are isomorphic. -/
theorem prim_orbits {κ : Type*} [Fintype κ] (D : SimpleDecomp J κ) :
    (∀ c : J, IsPrim c → ∃! a, D.z a ∘ⱼ c = c) ∧ (∀ a, ∃ c : J, IsPrim c ∧ D.z a ∘ⱼ c = c) ∧
      ∀ (c d : J) (a b : κ), IsPrim c → IsPrim d → D.z a ∘ⱼ c = c → D.z b ∘ⱼ d = d →
        ((∃ g : JAut J, g.1 c = d) ↔
          Nonempty (JIso (Face (D.central a).idem) (Face (D.central b).idem))) := by
  classical
  -- a primitive idempotent of an ideal as an element of the direct sum
  have hsingle : ∀ (c : J) (a : κ) (h : D.z a ∘ⱼ c = c),
      D.iso.1 c = single a (Face.mk (D.central a).idem c h) := fun c a h => by
    refine PiLp.ext fun b => Face.incl_injective _ ?_
    rw [D.incl_iso]
    rcases eq_or_ne b a with rfl | hb
    · rw [single_same]; exact h
    · rw [single_ne hb, map_zero]
      conv_lhs => rw [← h]
      rw [(D.central b).mul, D.orth b a hb, map_zero, LinearMap.zero_apply]
  have hprim : ∀ (c : J) (a : κ) (h : D.z a ∘ⱼ c = c), IsPrim c →
      IsPrim (Face.mk (D.central a).idem c h) := fun c a h hc => by
    have h1 := D.iso.map_prim hc
    rw [hsingle c a h] at h1
    obtain ⟨b, d, hd, hbd⟩ := pi_isPrim.1 h1
    rcases eq_or_ne a b with rfl | hab
    · rwa [single_injective a hbd]
    · have h2 := congrArg (fun z : PiLp 2 _ => z b) hbd
      simp only [single_same, single_ne hab.symm] at h2
      exact absurd h2.symm hd.ne_zero
  refine ⟨fun c hc => ?_, fun a => ?_, fun c d a b hc hd ha hb => ⟨fun ⟨g, hg⟩ => ?_, ?_⟩⟩
  · obtain ⟨a, x, hx, hax⟩ := pi_isPrim.1 (D.iso.map_prim hc)
    have h1 : ∀ b, D.z b ∘ⱼ c = Face.incl _
        ((single a x : PiLp 2 fun a => Face (D.central a).idem) b) := fun b => by
      rw [← hax, D.incl_iso]
    have h2 : D.z a ∘ⱼ c = c := by
      have h3 : ∑ b, D.z b ∘ⱼ c = D.z a ∘ⱼ c := sum_eq_single_of_mem a (mem_univ a)
        fun b _ h => by rw [h1, single_ne h, map_zero]
      rw [← h3, D.sum_mul]
    refine ⟨a, h2, fun b hb => ?_⟩
    by_contra h
    change D.z b ∘ⱼ c = c at hb
    rw [h1, single_ne h, map_zero] at hb
    exact hc.ne_zero hb.symm
  · obtain ⟨F, -⟩ := exists_frame_rank (0 : Face (D.central a).idem)
    have := (D.simple a).1
    exact ⟨_, Face.isPrim_incl _ (F.prim ⟨0, rank_pos⟩), Face.mul_incl _ _⟩
  · -- the automorphism maps the summand `a` onto a summand, which contains `d`
    let φ := D.iso.symm.trans ((JIso.ofAut g).trans D.iso)
    obtain ⟨r, f, hf⟩ := φ.map_single D.simple D.simple a
    have h1 := hf (Face.mk _ c ha)
    rw [← hsingle c a ha] at h1
    change D.iso.1 (g.1 (D.iso.symm.1 (D.iso.1 c))) = _ at h1
    rw [JIso.symm_apply_apply, hg, hsingle d b hb] at h1
    rcases eq_or_ne r b with rfl | hr
    · exact ⟨f⟩
    · have h2 := congrArg (fun z : PiLp 2 _ => z b) h1
      simp only [single_same, single_ne hr.symm] at h2
      exact absurd h2 (hprim d b hb hd).ne_zero
  · rintro ⟨ψ⟩
    -- move `c` to the summand `b` and there to `d`
    obtain ⟨g, hg⟩ := (D.simple b).frameTransitive.prim_orbit
      (ψ.map_prim (hprim c a ha hc)) (hprim d b hb hd)
    obtain ⟨φ, hφ⟩ := (ψ.trans (JIso.ofAut g)).exists_extend
      (K := fun p => Face (D.central p).idem)
    refine ⟨(D.iso.trans (φ.trans D.iso.symm)).toAut, D.iso.1.injective ?_⟩
    change D.iso.1 (D.iso.symm.1 (φ.1 (D.iso.1 c))) = _
    rw [JIso.apply_symm_apply, hsingle c a ha, hφ, hsingle d b hb]
    exact congrArg _ hg

end Decomposition

end GibbsChart
