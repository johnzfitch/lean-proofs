/-
A faster version of the computation in `Program.lean`, for long intervals, where many test vectors
and many terms are needed.

Nearly all the work of the program is in sums of products `∑_a q_a m_{l+a}`. Here they are read off
from one product of two large integers: with `X = 2^{w+1} + 2` the list `a_0, a_1, …` is stored as
`∑ a_i X^i`, and the product of `∑_i q_{n-1-i} X^i` and `∑_i m_i X^i` has the sums as its digits in
base `X`, if they are all smaller than `X/2`. `Packed.lean` proves that a positive answer of
`Cert.checkP` implies a positive answer of `Cert.check`. (With `X = 2^{w+1}` the kernel is slow: it
keeps a table of the numbers that it has met, sorted by the last binary digits, and these would
often be zero.)
-/
import KernelCertificates.Program

namespace KernelCertificates

/-- `X^n = (2^{w+1} + 2)^n`. -/
def powX (w n : ℕ) : ℤ := (((2 ^ (w + 1) + 2) ^ n : ℕ) : ℤ)

/-- `X/2 = 2^w + 1`. -/
def halfX (w : ℕ) : ℤ := ((2 ^ w + 1 : ℕ) : ℤ)

/-- `∑ a_i X^i`. -/
def pack (X : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: l => a + X * pack X l

/-- The digit of `N` at `X^0`, between `-X/2` and `X/2`. -/
def digit (w : ℕ) (N : ℤ) : ℤ := (N + halfX w) % powX w 1 - halfX w

/-- The first digits of `N`. -/
def unpack (w : ℕ) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n + 1, N => digit w N :: unpack w n ((N + halfX w) / powX w 1)

/-- The part of the product `a b` from `X^{n-1}` on, divided by `X^{n-1}` and rounded. -/
def corr (w n : ℕ) (a b : ℤ) : ℤ :=
  (powX w 2 * (a * b) + halfX w * powX w n) / powX w (n + 1)

namespace Cert

/-- The part of the list of the moments that is used. -/
def midsT (C : Cert) : List ℤ := C.mids.take (2 * C.M)

/-- The test vectors as integers. -/
def PQ (C : Cert) (w : ℕ) : List ℤ := C.Q.map fun q => pack (powX w 1) q.reverse

/-- The matrix `C.B`. -/
def BP (C : Cert) (w : ℕ) : List (List ℤ) :=
  C.Q.map fun q => unpack w C.M
    (corr w q.length (pack (powX w 1) q.reverse) (pack (powX w 1) C.midsT))

/-- The rows of `C.B` as integers. -/
def PB (C : Cert) (w : ℕ) : List ℤ := (C.BP w).map (pack (powX w 1))

/-- The matrix `C.V`. -/
def VP (C : Cert) (w : ℕ) : List (List ℤ) := (C.BP w).map fun b => pmul C.cs b

/-- The rows of `C.V` as integers. -/
def PV (C : Cert) (w : ℕ) : List ℤ := (C.VP w).map fun v => pack (powX w 1) v.reverse

/-- The matrix `C.gram`. -/
def gramP (C : Cert) (w : ℕ) : List (List ℤ) :=
  C.Q.map fun q => (C.PB w).map fun b => digit w
    (corr w q.length (pack (powX w 1) q.reverse) b)

/-- The matrix `C.form`. -/
def formP (C : Cert) (w : ℕ) : List (List ℤ) :=
  (C.PV w).map fun v => (C.PB w).map fun b => digit w (corr w C.M v b)

/-- The list `C.nV`. -/
def nVP (C : Cert) (w : ℕ) : List ℕ := (C.VP w).map l1

/-- The sums are smaller than `X/2`. -/
def sizes (C : Cert) (w : ℕ) : Bool :=
  (C.Q.all fun q => Nat.blt (q.length * (l1 q * l1 C.midsT)) (2 ^ w)) &&
  (C.Q.all fun q => (C.BP w).all fun b => Nat.blt (q.length * (l1 q * l1 b)) (2 ^ w)) &&
  ((C.VP w).all fun v => (C.BP w).all fun b => Nat.blt (C.M * (l1 v * l1 b)) (2 ^ w))

/-! The functions of `Program.lean` with the matrices as arguments. -/

/-- `Cert.errA`. -/
def errA' (C : Cert) (nV : List ℕ) (i j : ℕ) : ℕ :=
  C.R * (C.nQ.getD j 0 * nV.getD i 0 + C.nQ.getD i 0 * nV.getD j 0) +
    C.R * C.R * (C.nQ.getD i 0 * C.nQ.getD j 0) * l1 C.cs

/-- `Cert.cell`. -/
def cell' (C : Cert) (G A : List (List ℤ)) (u : ℕ) (i j : ℕ) : ℤ :=
  ((C.Sc * C.S * u : ℕ) : ℤ) * entry G i j - (C.K : ℤ) * entry A i j

/-- `Cert.errC`. -/
def errC' (C : Cert) (nV : List ℕ) (u : ℕ) (i j : ℕ) : ℕ :=
  C.Sc * C.S * u * C.errG i j + C.K * C.errA' nV i j

/-- `Cert.checkG`. -/
def checkG' (C : Cert) (G : List (List ℤ)) : Bool :=
  allB (fun i => decide
    (sumZ (fun j => (((entry G i j).natAbs + C.errG i j : ℕ) : ℤ)) C.m ≤ C.g)) C.m

/-- `Cert.checkT`. -/
def checkT' (C : Cert) (A : List (List ℤ)) (nV : List ℕ) : Bool :=
  decide ((C.tr : ℤ) ≤ sumZ (fun i => entry A i i - C.errA' nV i i) C.m)

/-- `Cert.checkLo`. -/
def checkLo' (C : Cert) (G A : List (List ℤ)) (nV : List ℕ) (n lo : ℕ) : Bool :=
  Nat.blt n C.m && allB (fun i => decide (0 < sumZ (fun j => cond (Nat.beq i j)
    (-C.cell' G A lo i j - C.errC' nV lo i j)
    (-(((C.cell' G A lo i j).natAbs + C.errC' nV lo i j : ℕ) : ℤ))) (n + 1))) (n + 1)

/-- `Cert.checkUp`. -/
def checkUp' (C : Cert) (G A : List (List ℤ)) (nV : List ℕ) (n mu : ℕ) : Bool :=
  Nat.ble n C.m && allB (fun i => decide (0 ≤ sumZ (fun j => cond (Nat.beq i j)
    (C.cell' G A (C.pen n mu i j) i j - C.errC' nV (C.pen n mu i j) i j)
    (-(((C.cell' G A (C.pen n mu i j) i j).natAbs + C.errC' nV (C.pen n mu i j) i j : ℕ) : ℤ)))
      C.m)) C.m

/-- `Cert.checkAll`. -/
def checkAll' (C : Cert) (G A : List (List ℤ)) (nV : List ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, b :: l => C.checkLo' G A nV n b.1 && C.checkUp' G A nV n b.2 &&
      C.checkAll' G A nV (n + 1) l

/-- The complete check. -/
def checkP (C : Cert) (w : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  C.check0 && C.sizes w && C.checkG' (C.gramP w) && C.checkT' (C.formP w) (C.nVP w) &&
    C.checkAll' (C.gramP w) (C.formP w) (C.nVP w) 0 l

end Cert

end KernelCertificates
