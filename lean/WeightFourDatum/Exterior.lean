/-
"The Weight-Four Datum", tools for `Λ³V`: the rules for `a ∧ b ∧ c`, its inner product, linear maps
given by formulas on the `a ∧ b ∧ c`, and the operators that a linear map `f` of `V` induces on one
and on two factors.
-/
import WeightFourDatum.Cyclic

namespace WeightFourDatum

noncomputable section

open Albert LinearMap
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Calculus with `a ∧ b ∧ c` -/

lemma wedge_rotate (a b c : V) : wedge b c a = wedge a b c := by
  have h := (exteriorPower.ιMulti ℝ 3).map_perm ![a, b, c] (finRotate 3)
  rw [show ![a, b, c] ∘ finRotate 3 = ![b, c, a] from
    funext fun i => by fin_cases i <;> rfl] at h
  rw [wedge, h, sign_finRotate]
  simp [wedge]

lemma wedge_swap (a b c : V) : wedge b a c = -wedge a b c := by
  have h := (exteriorPower.ιMulti ℝ 3).map_swap ![a, b, c] (i := 0) (j := 1) (by decide)
  rw [show ![a, b, c] ∘ Equiv.swap (0 : Fin 3) 1 = ![b, a, c] from
    funext fun i => by fin_cases i <;> rfl] at h
  exact h

lemma wedge_self (a c : V) : wedge a a c = 0 :=
  (exteriorPower.ιMulti ℝ 3).map_eq_zero_of_eq ![a, a, c] (i := 0) (j := 1) rfl (by decide)

lemma wedge_add_left (a a' b c : V) : wedge (a + a') b c = wedge a b c + wedge a' b c :=
  (exteriorPower.ιMulti ℝ 3).map_vecCons_add ![b, c] a a'

lemma wedge_smul_left (r : ℝ) (a b c : V) : wedge (r • a) b c = r • wedge a b c :=
  (exteriorPower.ιMulti ℝ 3).map_vecCons_smul ![b, c] r a

lemma wedge_add_mid (a b b' c : V) : wedge a (b + b') c = wedge a b c + wedge a b' c := by
  rw [← wedge_rotate a, wedge_add_left, wedge_rotate a b, wedge_rotate a b']

lemma wedge_smul_mid (r : ℝ) (a b c : V) : wedge a (r • b) c = r • wedge a b c := by
  rw [← wedge_rotate a, wedge_smul_left, wedge_rotate a b]

lemma wedge_add_right (a b c c' : V) : wedge a b (c + c') = wedge a b c + wedge a b c' := by
  rw [wedge_rotate c a b, wedge_rotate c' a b, wedge_rotate (c + c') a b, wedge_add_left]

lemma wedge_smul_right (r : ℝ) (a b c : V) : wedge a b (r • c) = r • wedge a b c := by
  rw [wedge_rotate c a b, wedge_rotate (r • c) a b, wedge_smul_left]

lemma wedge_self_right (a c : V) : wedge a c a = 0 := by rw [wedge_rotate a a c, wedge_self]
lemma wedge_self_mid (a c : V) : wedge a c c = 0 := by rw [← wedge_rotate, wedge_self]

/-- The norm of the paper: `⟨a ∧ b ∧ c, a' ∧ b' ∧ c'⟩` is the determinant of the inner products. -/
lemma inner_wedge (a b c a' b' c' : V) : (inner ℝ (wedge a b c) (wedge a' b' c') : ℝ) =
    inner ℝ a a' * inner ℝ b b' * inner ℝ c c' - inner ℝ a a' * inner ℝ b c' * inner ℝ c b' -
      inner ℝ a b' * inner ℝ b a' * inner ℝ c c' + inner ℝ a b' * inner ℝ b c' * inner ℝ c a' +
      inner ℝ a c' * inner ℝ b a' * inner ℝ c b' - inner ℝ a c' * inner ℝ b b' * inner ℝ c a' := by
  rw [wedge, wedge, exteriorPower.inner_ιMulti_ιMulti, Matrix.det_fin_three]
  simp
  ring

/-- An alternating trilinear function given by a formula. -/
def liftAlt {W M : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup M] [Module ℝ M]
    (f : W → W → W → M) (h1 : ∀ a a' b c, f (a + a') b c = f a b c + f a' b c)
    (h2 : ∀ (r : ℝ) a b c, f (r • a) b c = r • f a b c)
    (h3 : ∀ a b c, f b c a = f a b c) (h4 : ∀ a c, f a a c = 0) : W [⋀^Fin 3]→ₗ[ℝ] M :=
  have h1' : ∀ a b b' c, f a (b + b') c = f a b c + f a b' c := fun a b b' c => by
    rw [← h3 a, h1, h3 a, h3 a]
  have h2' : ∀ (r : ℝ) a b c, f a (r • b) c = r • f a b c := fun r a b c => by
    rw [← h3 a, h2, h3 a]
  have h1'' : ∀ a b c c', f a b (c + c') = f a b c + f a b c' := fun a b c c' => by
    rw [h3 (c + c'), h1, h3 c, h3 c']
  have h2'' : ∀ (r : ℝ) a b c, f a b (r • c) = r • f a b c := fun r a b c => by
    rw [h3 (r • c), h2, h3 c]
  { MultilinearMap.mk' (fun v : Fin 3 → W => f (v 0) (v 1) (v 2))
      (fun v i x y => by
        fin_cases i
        · simpa using h1 x y (v 1) (v 2)
        · simpa using h1' (v 0) x y (v 2)
        · simpa using h1'' (v 0) (v 1) x y)
      (fun v i r x => by
        fin_cases i
        · simpa using h2 r x (v 1) (v 2)
        · simpa using h2' r (v 0) x (v 2)
        · simpa using h2'' r (v 0) (v 1) x) with
    map_eq_zero_of_eq' := fun v i j h hij => by
      change f (v 0) (v 1) (v 2) = 0
      have h5 : ∀ a b : W, f a b a = 0 := fun a b => by rw [← h3, ← h3, h4]
      have h6 : ∀ a b : W, f a b b = 0 := fun a b => by rw [← h3, h4]
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h
           rw [h]
           first | exact h4 _ _ | exact h5 _ _ | exact h6 _ _) }

/-- The linear map on `Λ³V` with prescribed values on the `a ∧ b ∧ c`. -/
def liftWedge {M : Type*} [AddCommGroup M] [Module ℝ M] (f : V → V → V → M)
    (h1 : ∀ a a' b c, f (a + a') b c = f a b c + f a' b c)
    (h2 : ∀ (r : ℝ) a b c, f (r • a) b c = r • f a b c)
    (h3 : ∀ a b c, f b c a = f a b c) (h4 : ∀ a c, f a a c = 0) : ⋀[ℝ]^3 V →ₗ[ℝ] M :=
  exteriorPower.alternatingMapLinearEquiv (liftAlt f h1 h2 h3 h4)

@[simp] lemma liftWedge_apply {M : Type*} [AddCommGroup M] [Module ℝ M] (f : V → V → V → M)
    (h1 h2 h3 h4) (a b c : V) : liftWedge f h1 h2 h3 h4 (wedge a b c) = f a b c := by
  rw [liftWedge, wedge, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]; rfl

/-- `f a ∧ b ∧ c + a ∧ f b ∧ c + a ∧ b ∧ f c`: the derivation of `Λ³V` given by `f`. -/
def der3 (f : Module.End ℝ V) : Module.End ℝ (⋀[ℝ]^3 V) :=
  liftWedge (fun a b c => wedge (f a) b c + wedge a (f b) c + wedge a b (f c))
    (fun _ _ _ _ => by simp only [map_add, wedge_add_left]; abel)
    (fun _ _ _ _ => by simp only [map_smul, wedge_smul_left, smul_add])
    (fun a b c => by rw [wedge_rotate a, wedge_rotate a, wedge_rotate (f a)]; abel)
    (fun a c => by rw [wedge_self, wedge_swap a (f a)]; abel)

/-- `f a ∧ f b ∧ c + f a ∧ b ∧ f c + a ∧ f b ∧ f c`: `f` on each pair of factors. -/
def pair3 (f : Module.End ℝ V) : Module.End ℝ (⋀[ℝ]^3 V) :=
  liftWedge (fun a b c => wedge (f a) (f b) c + wedge (f a) b (f c) + wedge a (f b) (f c))
    (fun _ _ _ _ => by simp only [map_add, wedge_add_left]; abel)
    (fun _ _ _ _ => by simp only [map_smul, wedge_smul_left, smul_add])
    (fun a b c => by rw [wedge_rotate a, wedge_rotate (f a), wedge_rotate (f a)]; abel)
    (fun a c => by rw [wedge_self, wedge_swap a (f a)]; abel)

lemma der3_wedge (f : Module.End ℝ V) (a b c : V) : der3 f (wedge a b c) =
    wedge (f a) b c + wedge a (f b) c + wedge a b (f c) := liftWedge_apply ..

lemma pair3_wedge (f : Module.End ℝ V) (a b c : V) : pair3 f (wedge a b c) =
    wedge (f a) (f b) c + wedge (f a) b (f c) + wedge a (f b) (f c) := liftWedge_apply ..

lemma der3_sq (f : Module.End ℝ V) : der3 f * der3 f = der3 (f * f) + (2 : ℝ) • pair3 f :=
  wedge_ext fun a b c => by
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, der3_wedge,
      pair3_wedge, map_add]
    module

end

end WeightFourDatum
