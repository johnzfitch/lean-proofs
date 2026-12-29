/-
"On the Eliminability of Isomorphic Intermediate Representations in Polyglot Runtime Boundaries",
two facts about byte contents that Sections 2 to 4 use. Base64 encoding is invertible on contents
and changes the bytes, so it is not a payload isomorphism, and encoding followed by decoding is one.
Reading a zero-terminated string cuts the content at its first zero byte, so it is a payload
isomorphism only on contents without a zero byte.
-/
import Eliminability.Factorization
import Mathlib.Data.List.TakeWhile

namespace Eliminability

open CategoryTheory

/-! ### Base64 -/

/-- The Base64 alphabet of RFC 4648: `A`-`Z`, `a`-`z`, `0`-`9`, `+`, `/`. -/
def base64Char (i : Fin 64) : Byte :=
  if i.val < 26 then Fin.ofNat 256 (65 + i)
  else if i.val < 52 then Fin.ofNat 256 (71 + i)
  else if i.val < 62 then Fin.ofNat 256 (i - 4)
  else if i.val = 62 then 43 else 47

/-- The character of a number below 64. -/
def sextet (a : ℕ) : Byte := base64Char (Fin.ofNat 64 a)

/-- Base64 encoding with padding: three bytes become four characters. `61` is the character `=`. -/
def base64 : Bytes → Bytes
  | [] => []
  | [a] => [sextet (a / 4), sextet (a % 4 * 16), 61, 61]
  | [a, b] => [sextet (a / 4), sextet (a % 4 * 16 + b / 16), sextet (b % 16 * 4), 61]
  | a :: b :: c :: t => sextet (a / 4) :: sextet (a % 4 * 16 + b / 16) ::
      sextet (b % 16 * 4 + c / 64) :: sextet (c % 64) :: base64 t

lemma base64Char_injective : Function.Injective base64Char := by decide +kernel

lemma sextet_eq_iff {a b : ℕ} (ha : a < 64) (hb : b < 64) : sextet a = sextet b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg Fin.val (base64Char_injective h)
  simpa [Fin.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

lemma sextet_ne (a : ℕ) : sextet a ≠ 61 :=
  (by decide +kernel : ∀ i, base64Char i ≠ 61) _

/-- Base64 encoding loses nothing. -/
theorem base64_injective : Function.Injective base64 := by
  have ne := sextet_ne
  have ne' := fun a => (sextet_ne a).symm
  intro x
  induction x using base64.induct with
  | case1 =>
    intro y h
    rcases y with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> first | rfl | simp [base64] at h
  | case2 a =>
    intro y h
    rcases y with _ | ⟨a', _ | ⟨b', _ | ⟨c', t'⟩⟩⟩ <;>
      try (exfalso; revert h; simp [base64, ne']; done)
    simp only [base64, List.cons.injEq, and_true] at h ⊢
    have := a.2; have := a'.2
    rw [sextet_eq_iff (by omega) (by omega), sextet_eq_iff (by omega) (by omega)] at h
    exact Fin.ext (by omega)
  | case3 a b =>
    intro y h
    rcases y with _ | ⟨a', _ | ⟨b', _ | ⟨c', t'⟩⟩⟩ <;>
      try (exfalso; revert h; simp [base64, ne, ne']; done)
    simp only [base64, List.cons.injEq, and_true] at h ⊢
    have := a.2; have := a'.2; have := b.2; have := b'.2
    rw [sextet_eq_iff (by omega) (by omega), sextet_eq_iff (by omega) (by omega),
      sextet_eq_iff (by omega) (by omega)] at h
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  | case4 a b c t ih =>
    intro y h
    rcases y with _ | ⟨a', _ | ⟨b', _ | ⟨c', t'⟩⟩⟩ <;>
      try (exfalso; revert h; simp [base64, ne]; done)
    simp only [base64, List.cons.injEq] at h ⊢
    have := a.2; have := a'.2; have := b.2; have := b'.2; have := c.2; have := c'.2
    rw [sextet_eq_iff (by omega) (by omega), sextet_eq_iff (by omega) (by omega),
      sextet_eq_iff (by omega) (by omega), sextet_eq_iff (by omega) (by omega)] at h
    exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega), ih h.2.2.2.2⟩

/-- The set of Base64 texts. -/
def base64Texts : ByteSeq := ⟨Set.range base64⟩

/-- Base64 encoding as a morphism of contents. -/
def encode : allBytes ⟶ base64Texts := fun x => ⟨base64 x.1, x.1, rfl⟩

/-- Base64 decoding, the inverse of encoding. -/
noncomputable def decode : base64Texts ⟶ allBytes := fun x => ⟨x.2.choose, trivial⟩

/-- **Definition 2.5 and the text after Theorem 4.2.** Base64 encoding is an isomorphism in
`ByteSeq` and not a payload isomorphism, because it changes the bytes. Decoding is not one either.
Encoding followed by decoding is, so `factorization_of_composite` applies to the pair, although
neither factor preserves the payload. -/
theorem base64_pair :
    IsIso (functionModel.U.map encode) ∧ ¬ functionModel.PayloadIso encode ∧
    ¬ functionModel.PayloadIso decode ∧ functionModel.PayloadIso (encode ≫ decode) := by
  have h1 : encode ≫ decode = 𝟙 _ := funext fun x => Subtype.ext <|
    base64_injective (Exists.choose_spec (⟨x.1, rfl⟩ : ∃ y, base64 y = base64 x.1))
  have h2 : decode ≫ encode = 𝟙 _ := funext fun x => Subtype.ext x.2.choose_spec
  have h3 : ¬ functionModel.PayloadIso encode := fun h =>
    absurd (((functionModel.payloadIso_iff _).1 h).2 ⟨[0], trivial⟩) (by decide +kernel)
  have h4 : functionModel.PayloadIso (encode ≫ decode) := CostModel.payloadIso_endo.2 h1
  exact ⟨⟨decode, h1, h2⟩, h3, fun h => h3 (h.of_comp_right h4), h4⟩

/-! ### Zero-terminated strings -/

/-- The content read from a zero-terminated string: everything before the first zero byte. -/
def cutAtZero (x : Bytes) : Bytes := x.takeWhile (· ≠ 0)

lemma cutAtZero_eq_iff (x : Bytes) : cutAtZero x = x ↔ (0 : Byte) ∉ x := by
  rw [cutAtZero, List.takeWhile_eq_self_iff]
  simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  exact ⟨fun h h0 => h 0 h0 rfl, fun h a ha e => h (e ▸ ha)⟩

/-- Sections 3.2 and 3.4: a transfer that reads a zero-terminated string is a payload isomorphism
exactly when no content has a zero byte. `C.GoString` is such a transfer, and so is the return path
through `C.CString` and `strlen`. So `U(φ₂) = id` in Section 3.2 needs the contents of `T_C` to be
free of zero bytes, which holds for JSON texts and not for every `char*` with a length. -/
theorem payloadIso_cut_iff {Rep : Type*} [Category* Rep] (M : CostModel Rep) {A B : Rep} (φ : A ⟶ B)
    (hAB : M.U.obj A = M.U.obj B)
    (h : ∀ x : (M.U.obj A).carrier, (((M.U.map φ : M.U.obj A ⟶ M.U.obj B) x :
      (M.U.obj B).carrier) : Bytes) = cutAtZero x) :
    M.PayloadIso φ ↔ ∀ x ∈ (M.U.obj A).carrier, (0 : Byte) ∉ x := by
  rw [M.payloadIso_iff, and_iff_right hAB]
  exact ⟨fun hp x hx => (cutAtZero_eq_iff x).1 ((h ⟨x, hx⟩).symm.trans (hp ⟨x, hx⟩)),
    fun hz x => (h x).trans ((cutAtZero_eq_iff _).2 (hz x x.2))⟩

end Eliminability
