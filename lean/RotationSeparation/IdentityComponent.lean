/-
"How many points can a rotation separate?", the group `G` of Definition 1.1 for `K = ℂ, ℍ`. The
paper takes `G` to be the identity component of the automorphism group of `H₃(K)` and cites that it
is `PU(3)`, `PSp(3)` or `F₄`.

An automorphism of `H₃(K)`, `K = ℂ, ℍ`, is a conjugation by a unitary matrix over `K` or, for
`K = ℂ`, such a conjugation after the complex conjugation of the entries. The second kind changes
the sign of `Im tr(xyz)` and is not in the identity component. With `TorusConjugate.lean` this
gives, for the three algebras, that the rotations in the sense of `IsRot` are the elements of the
identity component (`isRot_iff`).
-/
import RotationSeparation.TorusConjugate
import RotationSeparation.TwoPoints

namespace RotationSeparation

open Quaternion Oct Finset Matrix

variable {K : Alg}

/-! ### The elements of `H₃(K)` in `H₃(𝕆)` -/

/-- `H₃(K)` as a part of `H₃(𝕆)`. -/
def inO (x : H3 K) : H3 .O := ⟨x.1, x.2.1, fun _ _ => trivial⟩

lemma inO_inj {x y : H3 K} (h : inO x = inO y) : x = y :=
  Subtype.ext (congrArg (fun z : H3 .O => z.1) h)
lemma inO_Jm (x y : H3 K) : inO (Jm x y) = Jm (inO x) (inO y) := rfl
lemma inO_unitD (i : Fin 3) : inO (unitD K i) = unitD .O i := rfl

lemma en_inO_mem (x : H3 K) (k : Fin 3) : en (inO x) k ∈ K.sub := x.2.2 _ _

/-- The matrix with the single entry `a ∈ K` opposite to `k`. -/
noncomputable def XK (K : Alg) (k : Fin 3) (a : Oct) (ha : a ∈ K.sub) : H3 K :=
  ⟨(X k a).1, (X k a).2.1, fun i j => by
    have h : ∀ l, (Pi.single k a : Fin 3 → Oct) l ∈ K.sub := fun l => by
      by_cases hl : l = k
      · subst hl; rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hl]; exact K.sub.zero_mem
    fin_cases i <;> fin_cases j
    · exact ofR_mem K _
    · exact h 2
    · exact K.star_mem (h 1)
    · exact K.star_mem (h 2)
    · exact ofR_mem K _
    · exact h 0
    · exact h 1
    · exact K.star_mem (h 0)
    · exact ofR_mem K _⟩

lemma inO_XK (k : Fin 3) {a : Oct} (ha : a ∈ K.sub) : inO (XK K k a ha) = X k a := rfl

lemma isPrimIdem_unitK (i : Fin 3) : IsPrimIdem (unitD K i) :=
  ⟨inO_inj (isPrimIdem_unitD i).1, (isPrimIdem_unitD i).2⟩

lemma ip_unitK (i : Fin 3) (x : H3 K) : ip (unitD K i).1 x.1 = dg x.1 i := ip_unitD i (inO x)

lemma X_mul (k : Fin 3) (a b : Oct) :
    Jm (X (k + 1) a) (X (k + 2) b) = (1 / 2 : ℝ) • X k (star (a * b)) := by
  have hz : Oct.normSq 0 = 0 := by simp [Oct.normSq]
  rw [Jm_polar, X, X, lO_add, Jm_self_lO, Jm_self_lO, Jm_self_lO, X, lO_smul, lO_smul, lO_add,
    lO_add]
  congr 1
  refine ext_lO ?_ fun l => ?_
  · rw [dg_lO, dg_lO]; funext l; fin_cases k <;> fin_cases l <;> simp [hz]
  · rw [en_lO, en_lO]; fin_cases k <;> fin_cases l <;> simp

/-! ### Conjugation by unitary matrices -/

lemma IsUn.mul {U V : M3H} (hU : IsUn K U) (hV : IsUn K V) : IsUn K (U * V) :=
  ⟨by rw [conjTranspose_mul, mul_assoc, ← mul_assoc Uᴴ, hU.1, one_mul, hV.1],
    fun i j => scal_mul hU.2 hV.2 i j⟩

lemma adU_mul (hK : K ≠ .O) {U V : M3H} (hU : IsUn K U) (hV : IsUn K V) :
    adU hK (hU.mul hV) = adU hK hU * adU hK hV :=
  aut_ext fun _ => Subtype.ext (adM_adM _).symm

lemma scal_real (r : ℝ) : (r : ℍ[ℝ]) ∈ scal K := by
  have h : (r : ℍ[ℝ]) = r • (1 : ℍ[ℝ]) := by ext <;> simp
  rw [h]; exact (scal K).smul_mem r (isScalars K).one_mem

lemma isUn_diagonal {d : Fin 3 → ℍ[ℝ]} (h : ∀ i, d i ∈ scal K) (hd : ∀ i, normSq (d i) = 1) :
    IsUn K (diagonal d) := by
  refine ⟨?_, fun i j => ?_⟩
  · rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    rw [Pi.star_apply, Quaternion.star_mul_self, hd]; rfl
  · by_cases hij : i = j
    · subst hij; rw [diagonal_apply_eq]; exact h i
    · rw [diagonal_apply_ne _ hij]; exact (scal K).zero_mem

lemma adU_diagonal (hK : K ≠ .O) {d : Fin 3 → ℍ[ℝ]} (hU : IsUn K (diagonal d)) (x : H3 K)
    (i j : Fin 3) : (adU hK hU x).1 i j = qO (d i * (x.1 i j).fst * star (d j)) := by
  rw [adU_apply, QO_apply, diagonal_conjTranspose, mul_diagonal, diagonal_mul]; rfl

/-- The conjugation by a diagonal unitary matrix in coordinates. -/
lemma adU_diagonal_eq (hK : K ≠ .O) {d : Fin 3 → ℍ[ℝ]} (hd : ∀ i, normSq (d i) = 1)
    (hU : IsUn K (diagonal d)) {x y : H3 K} (h1 : dg x.1 = dg y.1)
    (h2 : ∀ k, qO (d (k + 1) * (en (inO x) k).fst * star (d (k + 2))) = en (inO y) k) :
    adU hK hU x = y := by
  refine inO_inj (ext_lO (funext fun i => ?_) fun k => (adU_diagonal hK hU x _ _).trans (h2 k))
  have h3 : x.1 i i = ofR (dg x.1 i) := star_eq_self (congrFun (congrFun x.2.1 i) i)
  have h4 : ((adU hK hU x).1 i i).re = dg y.1 i := by
    rw [adU_diagonal, h3, ← h1, qO, Oct.re_def, fst_mk, fst_ofR, re_mul_comm, ← mul_assoc,
      Quaternion.star_mul_self, hd, ← Quaternion.coe_mul, Quaternion.re_coe, one_mul]
  exact h4

lemma qO_fst (hK : K ≠ .O) {a : Oct} (ha : a ∈ K.sub) : qO a.fst = a :=
  Oct.ext rfl (snd_eq_zero hK ha).symm

/-- An automorphism maps `E₁₁, E₂₂, E₃₃` to the projections on an orthonormal basis; hence it agrees
on them with a conjugation by a unitary matrix. -/
lemma exists_adU_unitD (hK : K ≠ .O) (g : AutJ K) :
    ∃ (U : M3H) (hU : IsUn K U), ∀ i, adU hK hU (unitD K i) = g (unitD K i) := by
  have h := fun i => exists_vec hK ((isPrimIdem_unitK i).map g)
  choose v hv hv1 hv2 using h
  have hip : ∀ i j, normSq (hh (v i) (v j)) = ip (unitD K i).1 (unitD K j).1 := fun i j => by
    rw [← AutJ.ip_map g, ← QO_FO hK (g (unitD K i)).2, ← QO_FO hK (g (unitD K j)).2, ip_QO, hv2,
      hv2, rt]
    have h1 : ∀ a, ((of fun a b => v i a * star (v i b) : M3H) *
        (of fun a b => v j a * star (v j b) : M3H)) a a =
        v i a * hh (v i) (v j) * star (v j a) := fun a => by
      simp only [mul_apply, of_apply, hh, mul_sum, sum_mul, mul_assoc]
    have h2 : ∀ a, (v i a * hh (v i) (v j) * star (v j a)).re =
        (hh (v i) (v j) * (star (v j a) * v i a)).re := fun a => by
      rw [mul_assoc, re_mul_comm, mul_assoc]
    rw [sum_congr rfl fun a _ => (congrArg _ (h1 a)).trans (h2 a), ← re_sum, ← mul_sum]
    change _ = (hh (v i) (v j) * hh (v j) (v i)).re
    rw [← hh_star (v i) (v j), Quaternion.self_mul_star, Quaternion.re_coe]
  have horth : ∀ i j, i ≠ j → hh (v i) (v j) = 0 := fun i j hij => by
    refine normSq_eq_zero.1 ?_
    rw [hip, ip_unitK]
    exact (congrFun (dg_unitD j) i).trans (Pi.single_eq_of_ne hij _)
  have hU : IsUn K (of fun a i => v i a) := by
    refine ⟨Matrix.ext fun i j => ?_, fun a i => hv i a⟩
    change hh (v i) (v j) = _
    by_cases hij : i = j
    · subst hij; rw [hv1, one_apply_eq]
    · rw [horth i j hij, one_apply_ne hij]
  refine ⟨_, hU, fun i => Subtype.ext ?_⟩
  rw [adU_apply, ← QO_FO hK (g (unitD K i)).2, hv2]
  congr 1
  have h1 : FO (unitD K i).1 = Matrix.single i i 1 := by
    have h2 : (unitD K i).1 = (unitD .O i).1 := rfl
    rw [h2, unitD_lO]
    refine Matrix.ext fun a b => Eq.trans (b := (lit (Pi.single i 1) 0 a b).fst) rfl ?_
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [lit, Matrix.single]
  rw [h1]
  refine Matrix.ext fun a b => ?_
  simp only [mul_apply, of_apply, conjTranspose_apply, Matrix.single_apply]
  rw [sum_eq_single i (fun c _ hc => by simp [hc.symm]) (by simp)]
  simp

/-- An automorphism of `H₃(K)` that fixes the three idempotents maps `X_k(a)` to some `X_k(b)`. -/
lemma map_XK {f : AutJ K} (hf : ∀ i, f (unitD K i) = unitD K i) (k : Fin 3) {a : Oct}
    (ha : a ∈ K.sub) :
    f (XK K k a ha) = XK K k (en (inO (f (XK K k a ha))) k) (en_inO_mem _ k) := by
  refine inO_inj (X_of_rel fun i hi => ?_)
  have h1 : Jm (unitD K i) (XK K k a ha) = (1 / 2 : ℝ) • XK K k a ha := inO_inj (X_rel hi a)
  have h2 := congrArg f h1
  rw [AutJ.map_Jm, hf, AutJ.map_smul] at h2
  exact congrArg inO h2

lemma normSq_map_XK {f : AutJ K} (hf : ∀ i, f (unitD K i) = unitD K i) (k : Fin 3) {a : Oct}
    (ha : a ∈ K.sub) : Oct.normSq (en (inO (f (XK K k a ha))) k) = Oct.normSq a := by
  have h := AutJ.ip_map f (XK K k a ha) (XK K k a ha)
  rw [map_XK hf] at h
  have h1 : ∀ b, ip (X k b).1 (X k b).1 = 2 * Oct.normSq b := fun b => by
    rw [ip_X, en_X, inn_self]
  have h2 := (h1 _).symm.trans (h.trans (h1 a))
  linarith

/-- Up to a conjugation by a unitary matrix an automorphism fixes `E₁₁`, `E₂₂`, `E₃₃`,
`E₁₂ + E₂₁` and `E₂₃ + E₃₂`. -/
lemma exists_normal (hK : K ≠ .O) (g : AutJ K) :
    ∃ (U : M3H) (hU : IsUn K U) (f : AutJ K), g = adU hK hU * f ∧
      (∀ i, f (unitD K i) = unitD K i) ∧ f (XK K 2 1 K.one_mem) = XK K 2 1 K.one_mem ∧
      f (XK K 0 1 K.one_mem) = XK K 0 1 K.one_mem := by
  obtain ⟨U, hU, h⟩ := exists_adU_unitD hK g
  set f := (adU hK hU)⁻¹ * g with hf
  have h1 : ∀ i, f (unitD K i) = unitD K i := fun i => by
    rw [hf, AutJ.mul_apply, ← h, AutJ.inv_apply]
  set c := en (inO (f (XK K 2 1 K.one_mem))) 2 with hc
  set b := en (inO (f (XK K 0 1 K.one_mem))) 0 with hb
  have hcK : c ∈ K.sub := en_inO_mem _ _
  have hbK : b ∈ K.sub := en_inO_mem _ _
  have n1 : Oct.normSq 1 = 1 := by simp [Oct.normSq]
  have hn : ∀ {a : Oct}, a ∈ K.sub → Oct.normSq a = 1 → normSq a.fst = 1 := fun {a} ha h => by
    rw [Oct.normSq, snd_eq_zero hK ha, map_zero, add_zero] at h; exact h
  have hm : ∀ {a : Oct}, a ∈ K.sub → a.fst ∈ scal K := fun ha => by
    rw [mem_scal, qO_fst hK ha]; exact ha
  have hc1 := hn hcK ((normSq_map_XK h1 2 K.one_mem).trans n1)
  have hb1 := hn hbK ((normSq_map_XK h1 0 K.one_mem).trans n1)
  have hD : IsUn K (diagonal ![c.fst, 1, star b.fst]) := isUn_diagonal
    (fun i => by
      fin_cases i
      exacts [hm hcK, (isScalars K).one_mem, (isScalars K).star_mem (hm hbK)])
    (fun i => by
      fin_cases i
      exacts [hc1, map_one _, (Quaternion.normSq_star _).trans hb1])
  have hd1 : ∀ i, normSq ((![c.fst, 1, star b.fst] : Fin 3 → ℍ[ℝ]) i) = 1 := fun i => by
    fin_cases i
    exacts [hc1, map_one _, (Quaternion.normSq_star _).trans hb1]
  have q0 : qO 0 = 0 := rfl
  have e1 : ∀ i, adU hK hD (unitD K i) = unitD K i := fun i =>
    adU_diagonal_eq hK hd1 hD rfl fun k => by
      rw [inO_unitD, en_unitD, fst_zero, mul_zero, zero_mul]; rfl
  have e2 : adU hK hD (XK K 2 1 K.one_mem) = XK K 2 c hcK := by
    refine adU_diagonal_eq hK hd1 hD ((dg_lO _ _).trans (dg_lO _ _).symm) fun k => ?_
    rw [inO_XK, inO_XK, X, X, en_lO, en_lO]
    fin_cases k
    · simp [q0]
    · simp [q0]
    · simp [qO_fst hK hcK]
  have e3 : adU hK hD (XK K 0 1 K.one_mem) = XK K 0 b hbK := by
    refine adU_diagonal_eq hK hd1 hD ((dg_lO _ _).trans (dg_lO _ _).symm) fun k => ?_
    rw [inO_XK, inO_XK, X, X, en_lO, en_lO]
    fin_cases k
    · simp [qO_fst hK hbK]
    · simp [q0]
    · simp [q0]
  have hinv : ∀ {x y : H3 K}, adU hK hD x = y → (adU hK hD)⁻¹ y = x := fun {x y} h => by
    rw [← h, AutJ.inv_apply]
  refine ⟨_, hU.mul hD, (adU hK hD)⁻¹ * f, ?_, fun i => ?_, ?_, ?_⟩
  · rw [adU_mul hK hU hD, hf]; group
  · rw [AutJ.mul_apply, h1, hinv (e1 i)]
  · rw [AutJ.mul_apply, map_XK h1, hinv e2]
  · rw [AutJ.mul_apply, map_XK h1, hinv e3]

/-! ### The map on the entries -/

open Classical in
/-- The map by which `f` acts on the entries opposite to `k`. -/
noncomputable def ent (f : AutJ K) (k : Fin 3) (a : Oct) : Oct :=
  if h : a ∈ K.sub then en (inO (f (XK K k a h))) k else 0

lemma ent_eq (f : AutJ K) (k : Fin 3) {a : Oct} (h : a ∈ K.sub) :
    ent f k a = en (inO (f (XK K k a h))) k := dite_eq_left h

lemma ent_mem (f : AutJ K) (k : Fin 3) {a : Oct} (h : a ∈ K.sub) : ent f k a ∈ K.sub := by
  rw [ent_eq f k h]; exact en_inO_mem _ _

lemma inO_map_XK {f : AutJ K} (hf : ∀ i, f (unitD K i) = unitD K i) (k : Fin 3) {a : Oct}
    (ha : a ∈ K.sub) : inO (f (XK K k a ha)) = X k (ent f k a) := by
  rw [map_XK hf, inO_XK, ent_eq f k ha]

lemma ent_add {f : AutJ K} (k : Fin 3) {a b : Oct} (ha : a ∈ K.sub) (hb : b ∈ K.sub) :
    ent f k (a + b) = ent f k a + ent f k b := by
  rw [ent_eq f k ha, ent_eq f k hb, ent_eq f k (K.sub.add_mem ha hb)]
  have h : XK K k (a + b) (K.sub.add_mem ha hb) = XK K k a ha + XK K k b hb :=
    inO_inj (X_add k a b)
  rw [h, AutJ.map_add]; rfl

lemma ent_smul {f : AutJ K} (k : Fin 3) (r : ℝ) {a : Oct} (ha : a ∈ K.sub) :
    ent f k (r • a) = r • ent f k a := by
  rw [ent_eq f k ha, ent_eq f k (K.sub.smul_mem r ha)]
  have h : XK K k (r • a) (K.sub.smul_mem r ha) = r • XK K k a ha := inO_inj (X_smul k r a)
  rw [h, AutJ.map_smul]; rfl

lemma ent_star_mul {f : AutJ K} (hf : ∀ i, f (unitD K i) = unitD K i) (k : Fin 3) {a b : Oct}
    (ha : a ∈ K.sub) (hb : b ∈ K.sub) :
    ent f k (star (a * b)) = star (ent f (k + 1) a * ent f (k + 2) b) := by
  have hab := K.star_mem (K.mul_mem ha hb)
  have h : Jm (XK K (k + 1) a ha) (XK K (k + 2) b hb) = (1 / 2 : ℝ) • XK K k _ hab :=
    inO_inj (X_mul k a b)
  have h1 := congrArg inO (congrArg f h)
  rw [AutJ.map_Jm, AutJ.map_smul, inO_Jm, inO_map_XK hf, inO_map_XK hf, X_mul] at h1
  have h2 := congrArg (fun z => en z k) h1
  change en ((1 / 2 : ℝ) • X k _) k = en ((1 / 2 : ℝ) • inO (f (XK K k _ hab))) k at h2
  rw [en_smul, en_smul, en_X, ← ent_eq f k hab] at h2
  exact (smul_right_injective Oct (by norm_num : (1 / 2 : ℝ) ≠ 0) h2).symm

/-- After the normalisation an automorphism acts on all entries by one homomorphism of `K`. -/
lemma exists_entrywise {f : AutJ K} (hf : ∀ i, f (unitD K i) = unitD K i)
    (h2 : f (XK K 2 1 K.one_mem) = XK K 2 1 K.one_mem)
    (h0 : f (XK K 0 1 K.one_mem) = XK K 0 1 K.one_mem) :
    ∃ φ : Oct → Oct, (∀ a ∈ K.sub, φ a ∈ K.sub) ∧ φ 1 = 1 ∧
      (∀ a ∈ K.sub, ∀ b ∈ K.sub, φ (a * b) = φ a * φ b) ∧
      (∀ a ∈ K.sub, ∀ b ∈ K.sub, φ (a + b) = φ a + φ b) ∧
      (∀ r : ℝ, ∀ a ∈ K.sub, φ (r • a) = r • φ a) ∧
      ∀ x : H3 K, ∀ i j, (f x).1 i j = φ (x.1 i j) := by
  have m1 := K.one_mem
  have o2 : ent f 2 1 = 1 := by rw [ent_eq f 2 m1, h2, inO_XK, en_X]
  have o0 : ent f 0 1 = 1 := by rw [ent_eq f 0 m1, h0, inO_XK, en_X]
  have s1 : star (1 : Oct) = 1 := by ext1 <;> simp
  have o1 : ent f 1 1 = 1 := by
    have := ent_star_mul hf 1 m1 m1
    rw [mul_one_oct, s1] at this
    rw [this]
    change star (ent f 2 1 * ent f 0 1) = 1
    rw [o2, o0, mul_one_oct, s1]
  have o : ∀ k, ent f k 1 = 1 := fun k => by fin_cases k; exacts [o0, o1, o2]
  have r1 : ∀ k, ∀ a ∈ K.sub, ent f k (star a) = star (ent f (k + 1) a) := fun k a ha => by
    have := ent_star_mul hf k ha m1
    rwa [mul_one_oct, o, mul_one_oct] at this
  have r2 : ∀ k, ∀ a ∈ K.sub, ent f k (star a) = star (ent f (k + 2) a) := fun k a ha => by
    have := ent_star_mul hf k m1 ha
    rwa [one_mul_oct, o, one_mul_oct] at this
  have r3 : ∀ k, ∀ a ∈ K.sub, ent f k a = ent f 0 a := fun k a ha => by
    have r4 : ∀ k, ent f (k + 1) a = ent f (k + 2) a := fun k =>
      star_injective ((r1 k a ha).symm.trans (r2 k a ha))
    fin_cases k
    exacts [rfl, (r4 0).trans (r4 1), r4 1]
  have r5 : ∀ a ∈ K.sub, ent f 0 (star a) = star (ent f 0 a) := fun a ha => by
    rw [r1 0 a ha, r3 _ a ha]
  have hr : ∀ r : ℝ, ent f 0 (ofR r) = ofR r := fun r => by
    have : ofR r = r • (1 : Oct) := by rw [← ofR_one, ofR_smul, mul_one]
    rw [this, ent_smul 0 r m1, o0]
  refine ⟨ent f 0, fun a ha => ent_mem f 0 ha, o0, fun a ha b hb => ?_,
    fun a ha b hb => ent_add 0 ha hb, fun r a ha => ent_smul 0 r ha, fun x => ?_⟩
  · refine star_injective ?_
    rw [← r5 _ (K.mul_mem ha hb), ent_star_mul hf 0 ha hb, r3 _ a ha, r3 _ b hb]
  · have h : f x = ∑ i, dg x.1 i • unitD K i +
        ∑ k, f (XK K k (en (inO x) k) (en_inO_mem x k)) := by
      have h3 : x = ∑ i, dg x.1 i • unitD K i +
          ∑ k, XK K k (en (inO x) k) (en_inO_mem x k) := by
        refine inO_inj ((eq_sum_X (inO x)).trans ?_)
        rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]; rfl
      conv_lhs => rw [h3]
      rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [AutJ.map_add, AutJ.map_smul, hf]
    have h4 : inO (f x) = lO (dg x.1) fun k => ent f 0 (en (inO x) k) := by
      have h5 : inO (f x) = ∑ i, dg x.1 i • unitD .O i + ∑ k, X k (ent f 0 (en (inO x) k)) := by
        rw [h, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
        have h6 : ∀ k, X k (ent f 0 (en (inO x) k)) =
            inO (f (XK K k (en (inO x) k) (en_inO_mem x k))) := fun k => by
          rw [inO_map_XK hf, r3 k _ (en_inO_mem x k)]
        rw [h6, h6, h6]; rfl
      rw [h5, eq_sum_X (lO _ _), dg_lO]
      simp only [en_lO]
    have h7 : (f x).1 = lit (dg x.1) fun k => ent f 0 (en (inO x) k) :=
      congrArg (fun z : H3 .O => z.1) h4
    have h8 : x.1 = lit (dg x.1) (en (inO x)) := (lit_eq x.2.1).symm
    intro i j
    rw [h7]
    conv_rhs => rw [h8]
    have m := en_inO_mem x
    fin_cases i <;> fin_cases j
    · exact (hr _).symm
    · rfl
    · exact (r5 _ (m 1)).symm
    · exact (r5 _ (m 2)).symm
    · exact (hr _).symm
    · rfl
    · rfl
    · exact (r5 _ (m 0)).symm
    · exact (hr _).symm

/-! ### `K = ℍ`: every automorphism is a conjugation -/

/-- Three quaternions with the relations of `i, j, k` are `q i q⁻¹, q j q⁻¹, q k q⁻¹`. -/
lemma exists_inner {p q : ℍ[ℝ]} (hp : p * p = -1) (hq : q * q = -1) (hpq : q * p = -(p * q)) :
    ∃ u : ℍ[ℝ], u ≠ 0 ∧ p * u = u * ⟨0, 1, 0, 0⟩ ∧ q * u = u * ⟨0, 0, 1, 0⟩ := by
  set i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩ with hi
  set j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩ with hj
  have ii : i * i = -1 := by ext <;> simp [hi]
  have jj : j * j = -1 := by ext <;> simp [hj]
  have ji : j * i = -(i * j) := by ext <;> simp [hi, hj]
  let F : ℍ[ℝ] → ℍ[ℝ] := fun z => z - p * z * i - q * z * j - p * q * z * (i * j)
  have h1 : ∀ z, p * F z = F z * i := fun z => by
    have e1 : p * F z = p * z - p * p * z * i - p * q * z * j - p * p * q * z * (i * j) := by
      simp only [F, mul_sub, mul_assoc]
    have e2 : F z * i = z * i - p * z * (i * i) - q * z * (j * i) - p * q * z * (i * (j * i)) := by
      simp only [F, sub_mul, mul_assoc]
    have e3 : i * (j * i) = j := by rw [ji, mul_neg, ← mul_assoc, ii]; simp
    rw [e1, e2, hp, ii, e3, ji]; noncomm_ring
  have h2 : ∀ z, q * F z = F z * j := fun z => by
    have e0 : q * (p * q) = p := by rw [← mul_assoc, hpq, neg_mul, mul_assoc, hq]; simp
    have e1 : q * F z = q * z - q * p * z * i - q * q * z * j - q * (p * q) * z * (i * j) := by
      simp only [F, mul_sub, mul_assoc]
    have e2 : F z * j = z * j - p * z * (i * j) - q * z * (j * j) - p * q * z * (i * (j * j)) := by
      simp only [F, sub_mul, mul_assoc]
    rw [e1, e2, hpq, hq, jj, e0]; noncomm_ring
  by_contra hc
  have h3 : ∀ z, F z = 0 := fun z => by
    by_contra h; exact hc ⟨F z, h, h1 z, h2 z⟩
  -- `F 1 - F i i - F j j - F k k = 4`
  have h4 : F 1 - F i * i - F j * j - F (i * j) * (i * j) = ((4 : ℝ) : ℍ[ℝ]) := by
    simp only [F]
    generalize p * q = r
    ext <;> simp [hi, hj] <;> ring
  rw [h3, h3, h3, h3] at h4
  have := congrArg (fun z : ℍ[ℝ] => z.re) h4
  simp at this

/-- Every automorphism of `H₃(ℍ)` is a conjugation by a unitary matrix. -/
theorem exists_adU_H (g : AutJ .H) : ∃ (U : M3H) (hU : IsUn .H U), g = adU (by decide) hU := by
  have hK : Alg.H ≠ .O := by decide
  obtain ⟨U, hU, f, hg, hf, h2, h0⟩ := exists_normal hK g
  obtain ⟨φ, hφ, h1, hm, ha, hs, hx⟩ := exists_entrywise hf h2 h0
  have mm : ∀ a : ℍ[ℝ], qO a ∈ Alg.H.sub := fun _ => mem_sub_H.2 rfl
  let ψ : ℍ[ℝ] → ℍ[ℝ] := fun a => (φ (qO a)).fst
  have hψ : ∀ a, φ (qO a) = qO (ψ a) := fun a => (qO_fst hK (hφ _ (mm a))).symm
  have ψ1 : ψ 1 = 1 := congrArg Oct.fst h1
  have ψm : ∀ a b, ψ (a * b) = ψ a * ψ b := fun a b => by
    change (φ (qO (a * b))).fst = _
    rw [qO_mul, hm _ (mm a) _ (mm b), hψ, hψ, ← qO_mul]; rfl
  have ψa : ∀ a b, ψ (a + b) = ψ a + ψ b := fun a b => by
    have : qO (a + b) = qO a + qO b := qL.map_add a b
    change (φ (qO (a + b))).fst = _
    rw [this, ha _ (mm a) _ (mm b)]; exact fst_add _ _
  have ψs : ∀ (r : ℝ) a, ψ (r • a) = r • ψ a := fun r a => by
    have : qO (r • a) = r • qO a := qL.map_smul r a
    change (φ (qO (r • a))).fst = _
    rw [this, hs _ _ (mm a)]; exact fst_smul _ _
  have ψn : ψ (-1) = -1 := by
    rw [← neg_one_smul ℝ, ψs, ψ1]
  set i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩ with hi
  set j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩ with hj
  have ii : i * i = -1 := by ext <;> simp [hi]
  have jj : j * j = -1 := by ext <;> simp [hj]
  have ji : j * i = (-1 : ℝ) • (i * j) := by ext <;> simp [hi, hj]
  obtain ⟨u, hu, u1, u2⟩ : ∃ u : ℍ[ℝ], u ≠ 0 ∧ ψ i * u = u * i ∧
      ψ j * u = u * j := exists_inner (by rw [← ψm, ii, ψn])
    (by rw [← ψm, jj, ψn]) (by rw [← ψm, ji, ψs, ψm, neg_one_smul])
  have h3 : ∀ a, ψ a * u = u * a := fun a => by
    have e : a = a.re • 1 + a.imI • i + a.imJ • j + a.imK • (i * j) := by
      ext <;> simp [hi, hj]
    have e1 : ψ a = a.re • 1 + a.imI • ψ i + a.imJ • ψ j + a.imK • (ψ i * ψ j) := by
      conv_lhs => rw [e]
      rw [ψa, ψa, ψa, ψs, ψs, ψs, ψs, ψ1, ψm]
    have e2 : ψ i * ψ j * u = u * (i * j) := by rw [mul_assoc, u2, ← mul_assoc, u1, mul_assoc]
    rw [e1]
    conv_rhs => rw [e]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, u1, u2, e2, one_mul, mul_one]
  have hn : normSq u ≠ 0 := fun h => hu (normSq_eq_zero.1 h)
  have hn0 : 0 < normSq u := lt_of_le_of_ne normSq_nonneg hn.symm
  set v := (√(normSq u))⁻¹ • u with hv
  have hv1 : normSq v = 1 := by
    rw [hv, Quaternion.normSq_smul, inv_pow, Real.sq_sqrt hn0.le, inv_mul_cancel₀ hn]
  have h4 : ∀ a, ψ a = v * a * star v := fun a => by
    have : ψ a * v = v * a := by rw [hv, mul_smul_comm, h3, smul_mul_assoc]
    rw [← this, mul_assoc, Quaternion.self_mul_star, hv1, Quaternion.coe_one, mul_one]
  have hD : IsUn .H (diagonal fun _ : Fin 3 => v) :=
    isUn_diagonal (fun _ => mem_scal_H v) fun _ => hv1
  have h5 : f = adU hK hD := aut_ext fun x => Subtype.ext (Matrix.ext fun a b => by
    rw [adU_diagonal, hx, ← h4, ← hψ, qO_fst hK (x.2.2 a b)])
  exact ⟨_, hU.mul hD, by rw [hg, h5, adU_mul]⟩

/-! ### `K = ℂ`: conjugations and the complex conjugation -/

/-- An automorphism of `H₃(ℂ)` is a conjugation by a unitary matrix, or such a conjugation after
the complex conjugation of the entries. -/
lemma exists_adU_or (g : AutJ .C) : ∃ (U : M3H) (hU : IsUn .C U) (f : AutJ .C),
    g = adU (by decide) hU * f ∧
      ((∀ x, FO (f x).1 = FO x.1) ∨ ∀ x, FO (f x).1 = (FO x.1).map star) := by
  have hK : Alg.C ≠ .O := by decide
  obtain ⟨U, hU, f, hg, hf, h2, h0⟩ := exists_normal hK g
  obtain ⟨φ, hφ, h1, hm, ha, hs, hx⟩ := exists_entrywise hf h2 h0
  refine ⟨U, hU, f, hg, ?_⟩
  set i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩ with hi
  have mi : qO i ∈ Alg.C.sub := mem_sub_C.2 ⟨rfl, rfl, rfl⟩
  have m1 := Alg.C.one_mem
  have h3 : ∀ a ∈ Alg.C.sub, (φ a).fst = a.fst.re • 1 + a.fst.imI • (φ (qO i)).fst := by
    intro a ma
    obtain ⟨k1, k2, k3⟩ := mem_sub_C.1 ma
    have e : a = a.fst.re • (1 : Oct) + a.fst.imI • qO i := by
      ext1
      · rw [fst_add, fst_smul, fst_smul, fst_one, fst_qO]
        ext <;> simp [hi, k2, k3]
      · rw [snd_add, snd_smul, snd_smul, snd_one, snd_qO, k1]; simp
    conv_lhs => rw [e]
    rw [ha _ (Alg.C.sub.smul_mem _ m1) _ (Alg.C.sub.smul_mem _ mi), hs _ _ m1, hs _ _ mi, h1,
      fst_add, fst_smul, fst_smul, fst_one]
  obtain ⟨k1, k2, k3⟩ := mem_sub_C.1 (hφ _ mi)
  set p := (φ (qO i)).fst with hp
  have h4 : p * p = -1 := by
    have e : qO i * qO i = (-1 : ℝ) • (1 : Oct) := by
      rw [← qO_mul]; ext1
      · rw [fst_qO, fst_smul, fst_one]; ext <;> simp [hi]
      · rw [snd_qO, snd_smul, snd_one, smul_zero]
    have e1 := congrArg Oct.fst ((hm _ mi _ mi).symm.trans ((congrArg φ e).trans (hs _ _ m1)))
    rw [fst_mul, k1, h1, fst_smul, fst_one] at e1
    simpa using e1
  have h5 := congrArg (fun z : ℍ[ℝ] => z.re) h4
  have h6 := congrArg (fun z : ℍ[ℝ] => z.imI) h4
  simp only [Quaternion.re_mul, Quaternion.imI_mul, k2, k3, Quaternion.re_neg, Quaternion.re_one,
    Quaternion.imI_neg, Quaternion.imI_one] at h5 h6
  have h7 : p.re = 0 := by
    by_contra h
    have : p.imI = 0 := by
      have h8 : p.re * p.imI = 0 := by linarith
      exact (mul_eq_zero.1 h8).resolve_left h
    rw [this] at h5; nlinarith [sq_nonneg p.re]
  have h8 : (p.imI - 1) * (p.imI + 1) = 0 := by rw [h7] at h5; linarith
  have key : ∀ x : H3 .C, ∀ a b, FO (f x).1 a b =
      (FO x.1 a b).re • 1 + (FO x.1 a b).imI • p := fun x a b => by
    change ((f x).1 a b).fst = _
    rw [hx, h3 _ (x.2.2 a b)]; rfl
  have mem : ∀ x : H3 .C, ∀ a b, (FO x.1 a b).imJ = 0 ∧ (FO x.1 a b).imK = 0 := fun x a b =>
    mem_scal_C.1 (FO_mem hK x.2 a b)
  rcases mul_eq_zero.1 h8 with h | h
  · left
    refine fun x => Matrix.ext fun a b => ?_
    rw [key]
    ext <;> simp [h7, k2, k3, (mem x a b).1, (mem x a b).2, show p.imI = 1 by linarith]
  · right
    refine fun x => Matrix.ext fun a b => ?_
    rw [key, map_apply]
    ext <;> simp [h7, k2, k3, (mem x a b).1, (mem x a b).2, show p.imI = -1 by linarith]

/-- `Im tr(xyz)`. -/
noncomputable def imTr (x y z : H3 .C) : ℝ := (FO x.1 * FO y.1 * FO z.1).trace.imI

lemma imTr_adU {U : M3H} (hU : IsUn .C U) (x y z : H3 .C) :
    imTr (adU (by decide) hU x) (adU (by decide) hU y) (adU (by decide) hU z) = imTr x y z := by
  have hK : Alg.C ≠ .O := by decide
  have h1 : ∀ w : H3 .C, FO (adU hK hU w).1 = U * FO w.1 * Uᴴ := fun w => rfl
  rw [imTr, h1, h1, h1, imTr]
  have h2 : U * FO x.1 * Uᴴ * (U * FO y.1 * Uᴴ) * (U * FO z.1 * Uᴴ) =
      U * (FO x.1 * FO y.1 * FO z.1 * Uᴴ) := by
    rw [show U * FO x.1 * Uᴴ * (U * FO y.1 * Uᴴ) * (U * FO z.1 * Uᴴ) =
      U * (FO x.1 * (Uᴴ * U) * FO y.1 * (Uᴴ * U) * FO z.1 * Uᴴ) by simp only [mul_assoc], hU.1,
      mul_one, mul_one]
  have m := fun w : H3 .C => FO_mem hK w.2
  have h3 := scal_mul (scal_mul (scal_mul (m x) (m y)) (m z)) hU.star.2
  rw [h2, trace_comm_C hU.2 h3, mul_assoc, hU.1, mul_one]

lemma imTr_star {f : AutJ .C} (hf : ∀ x, FO (f x).1 = (FO x.1).map star) (x y z : H3 .C) :
    imTr (f x) (f y) (f z) = -imTr x y z := by
  have hK : Alg.C ≠ .O := by decide
  have h1 : ∀ A B : M3H, (∀ i j, A i j ∈ scal .C) → (∀ i j, B i j ∈ scal .C) →
      A.map star * B.map star = (A * B).map star := fun A B hA hB => by
    refine Matrix.ext fun i j => ?_
    rw [map_apply, mul_apply, mul_apply, star_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [scal_C_comm (hA i l) (hB l j), star_mul]; rfl
  have m := fun w : H3 .C => FO_mem hK w.2
  rw [imTr, hf, hf, hf, h1 _ _ (m x) (m y), h1 _ _ (scal_mul (m x) (m y)) (m z), imTr]
  simp only [Matrix.trace, Matrix.diag_apply, map_apply, Fin.sum_univ_three, Quaternion.imI_add,
    Quaternion.imI_star]
  ring

/-- `Im tr(xyz)` is not identically `0`. -/
lemma exists_imTr : ∃ x y z : H3 .C, imTr x y z = 1 := by
  have mi : qO ⟨0, 1, 0, 0⟩ ∈ Alg.C.sub := mem_sub_C.2 ⟨rfl, rfl, rfl⟩
  refine ⟨XK .C 2 _ mi, XK .C 0 1 Alg.C.one_mem, XK .C 1 1 Alg.C.one_mem, ?_⟩
  have h : ∀ k a (ha : a ∈ Alg.C.sub), FO (XK .C k a ha).1 = FO (lit 0 (Pi.single k a)) :=
    fun _ _ _ => rfl
  rw [imTr, h, h, h]
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, FO, lit]

lemma continuous_FO (a b : Fin 3) : Continuous fun x : H3 .C => FO x.1 a b := by
  let F : H3 .C →ₗ[ℝ] ℍ[ℝ] :=
    { toFun := fun x => FO x.1 a b
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => congrFun (congrFun (FO_smul r x.1) a) b }
  exact F.continuous_of_finiteDimensional

/-- An element of the identity component of the automorphism group of `H₃(ℂ)` is a conjugation by a
unitary matrix. -/
theorem InIdentityComponent.exists_adU_C {g : AutJ .C} (hg : InIdentityComponent g) :
    ∃ (U : M3H) (hU : IsUn .C U), g = adU (by decide) hU := by
  have hK : Alg.C ≠ .O := by decide
  obtain ⟨γ, h0, h1, hc⟩ := hg
  obtain ⟨x, y, z, hxyz⟩ := exists_imTr
  have hpm : ∀ g : AutJ .C, (∃ (U : M3H) (hU : IsUn .C U), g = adU hK hU) ∨
      imTr (g x) (g y) (g z) = -1 := fun g => by
    obtain ⟨U, hU, f, hg, hf | hf⟩ := exists_adU_or g
    · left
      refine ⟨U, hU, ?_⟩
      have : f = 1 := aut_ext fun x => Subtype.ext (by
        rw [← QO_FO hK (f x).2, hf]; exact QO_FO hK x.2)
      rw [hg, this, mul_one]
    · right
      rw [hg, AutJ.mul_apply, AutJ.mul_apply, AutJ.mul_apply, imTr_adU, imTr_star hf, hxyz]
  have hpm' : ∀ g : AutJ .C, imTr (g x) (g y) (g z) = 1 ∨ imTr (g x) (g y) (g z) = -1 :=
    fun g => (hpm g).imp_left fun ⟨U, hU, h⟩ => by rw [h, imTr_adU, hxyz]
  refine (hpm g).resolve_right fun hneg => ?_
  have hcont : Continuous fun s => imTr (γ s x) (γ s y) (γ s z) := by
    have h2 : ∀ (w : H3 .C) a b, Continuous fun s => FO (γ s w).1 a b := fun w a b =>
      (continuous_FO a b).comp (hc w)
    simp only [imTr, Matrix.trace, Matrix.diag_apply, mul_apply]
    exact Quaternion.continuous_imI.comp (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ =>
        (continuous_finsetSum _ fun k _ => (h2 x _ _).mul (h2 y _ _)).mul (h2 z _ _))
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hcont (c := 0)
    ⟨1, by rw [h1, hneg]; norm_num⟩ ⟨0, by rw [h0]; exact zero_le_one.trans hxyz.ge⟩
  rcases hpm' (γ s) with h | h
  · exact one_ne_zero (h.symm.trans hs)
  · exact neg_ne_zero.2 one_ne_zero (h.symm.trans hs)

/-! ### The group `G` -/

/-- For `K = ℂ, ℍ` the elements of the identity component of the automorphism group of `H₃(K)` are
the conjugations by unitary matrices over `K`: `G = PU(3)` and `G = PSp(3)`. -/
theorem inIdentityComponent_iff_adU (hK : K ≠ .O) (g : AutJ K) :
    InIdentityComponent g ↔ ∃ (U : M3H) (hU : IsUn K U), g = adU hK hU := by
  refine ⟨fun h => ?_, fun ⟨U, hU, h⟩ => by rw [h]; exact (isRot_adU hK hU).path⟩
  cases K with
  | C => exact h.exists_adU_C
  | H => exact exists_adU_H g
  | O => exact absurd rfl hK

/-- **The group `G` of Definition 1.1.** For `K = ℂ, ℍ, 𝕆` the rotations in the sense of `IsRot`,
the automorphisms conjugate to an element of the torus, are the elements of the identity component
of the automorphism group of `H₃(K)`. This is fact (F1) for the three algebras. -/
theorem isRot_iff (g : AutJ K) : IsRot g ↔ InIdentityComponent g := by
  refine ⟨IsRot.path, fun h => ?_⟩
  by_cases hK : K = .O
  · subst hK; exact isRot_O g
  · obtain ⟨U, hU, rfl⟩ := (inIdentityComponent_iff_adU hK g).1 h
    exact isRot_adU hK hU

/-- **Definition 1.1** with the identity component `G` of the automorphism group:
`Λ_k(L) = sup {λ_k(g, p) : g ∈ G, Δ(g) ≤ L, p a primitive idempotent}`. -/
theorem LamJ_identityComponent (K : Alg) (k : ℕ) (L : ℝ) : LamJ K k L =
    sSup {l | ∃ g : AutJ K, ∃ p : H3 K, InIdentityComponent g ∧ IsPrimIdem p ∧ defectJ g ≤ L ∧
      l = lamJ k g (xhat p)} := by
  simp only [LamJ, isRot_iff]

/-- Proposition 11.1 with the identity component `G`: `Λ'_k(L)` is the supremum over `g ∈ G` with
`Δ(g) ≤ L` and the unit vectors of `V`. -/
theorem LamV_identityComponent (K : Alg) (k : ℕ) (L : ℝ) : LamV K k L =
    sSup {l | ∃ g : AutJ K, ∃ x : H3 K, InIdentityComponent g ∧ IsUnitV x ∧ defectJ g ≤ L ∧
      l = lamJ k g x} := by
  simp only [LamV, isRot_iff]

/-- The automorphism groups of `H₃(ℍ)` and `H₃(𝕆)` are connected. -/
theorem inIdentityComponent_of_ne_C (hK : K ≠ .C) (g : AutJ K) : InIdentityComponent g := by
  cases K with
  | C => exact absurd rfl hK
  | H => exact (inIdentityComponent_iff_adU (by decide) g).2 (exists_adU_H g)
  | O => exact (isRot_O g).path

/-- Fact (F1), last part: the automorphism group acts faithfully on `V`. -/
theorem eq_one_of_onV {g : AutJ K} (h : ∀ x ∈ VJ K, g x = x) : g = 1 := by
  refine aut_ext fun x => ?_
  have h1 : x - (tr x.1 / 3) • oneJ K ∈ VJ K := by
    change trL K _ = 0
    rw [map_sub, map_smul]
    change tr x.1 - tr x.1 / 3 * tr (oneJ K).1 = 0
    rw [tr_oneJ]; ring
  have h2 := h _ h1
  rw [AutJ.map_sub, AutJ.map_smul, AutJ.map_one'] at h2
  exact sub_left_injective h2

end RotationSeparation
