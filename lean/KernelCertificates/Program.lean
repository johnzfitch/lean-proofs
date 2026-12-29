/-
The computation behind the numerical tables of the shadow series, in integers.

A real number `x` is stored as an integer `m` with an error bound `r`, `|S x - m| ≤ r`, for a fixed
scale `S`. The program computes the moments `M_s` of `Moments.lean` by the recursion, from a large
index down, then the inner products of the test vectors `e_i = ∑_a q_{ia} f_a` (with integers
`q_{ia}`) with the `f_l`, and from them the matrices of the scalar products `⟨e_i, e_j⟩` and of the
finite sums `∑_{l<M} d_l ⟨f_l, e_i⟩ ⟨f_l, e_j⟩`. The last step compares the diagonal of a matrix
with the sums of its rows. `Soundness.lean` proves what a positive answer means. The definitions use
only lists and recursion, so that the kernel of Lean can evaluate them.
-/
import Mathlib.Data.Int.Notation
import Mathlib.Data.Nat.Notation

namespace KernelCertificates

/-- An approximation: `mid` is the integer, `rad` the bound for the error. -/
structure Ball where
  mid : ℤ
  rad : ℕ

/-- The product of two approximations with the scale `S`, rounded to the same scale. -/
def Ball.mulR (S : ℕ) (a b : Ball) : Ball :=
  ⟨a.mid * b.mid / S, (a.mid.natAbs * b.rad + b.mid.natAbs * a.rad + a.rad * b.rad) / S + 2⟩

/-- The parameters: `k = p/q`, `α = an/ad`, the scale `S` of the moments, the scale `Sc` of the
coefficients `c_l`, and approximations `x` of `tanh(L/4)`, `be` and `bo` of
`cosh(L/4)^{-2k} (e^{-αL/2} ∓ e^{αL/2})`. The number `W` is at least `L e^{αL/2}`. -/
structure Params where
  p : ℕ
  q : ℕ
  an : ℕ
  ad : ℕ
  S : ℕ
  Sc : ℕ
  x : Ball
  be : Ball
  bo : Ball
  W : ℕ

/-- One step of the recursion: `M_{s-1}` from `A ≈ M_s`, `B ≈ M_{s+1}` and the boundary term. -/
def nextMom (P : Params) (s : ℕ) (A B b : Ball) : Ball :=
  ⟨(((2 * P.an * P.q : ℕ) : ℤ) * A.mid + (((s * P.q + 2 * P.p) * P.ad : ℕ) : ℤ) * B.mid +
      ((2 * P.ad * P.q : ℕ) : ℤ) * b.mid) / ((s * P.ad * P.q : ℕ) : ℤ),
    (2 * P.an * P.q * A.rad + (s * P.q + 2 * P.p) * P.ad * B.rad + 2 * P.ad * P.q * b.rad) /
      (s * P.ad * P.q) + 2⟩

/-- The moments `M_s, …, M_{s+n+1}`; `pw` is an approximation of `tanh(L/4)^s`, and `b`, `b'` are
the factors of the boundary terms for the index `s` and for the index `s + 1`. -/
def moms (P : Params) : ℕ → ℕ → Ball → Ball → Ball → List Ball
  | 0, _, pw, _, _ =>
    [⟨0, P.W * (pw.mid.natAbs + pw.rad)⟩, ⟨0, P.W * (pw.mid.natAbs + pw.rad)⟩]
  | n + 1, s, pw, b, b' =>
    match moms P n (s + 1) (pw.mulR P.S P.x) b' b with
    | A :: B :: l =>
      nextMom P (s + 1) A B ((pw.mulR P.S P.x).mulR P.S b') :: A :: B :: l
    | _ => []

/-- Lower approximations of the coefficients `c_l`, with the scale `Sc`. -/
def coeffs (P : Params) : ℕ → ℕ → ℕ → List ℤ
  | 0, _, _ => []
  | n + 1, l, c => (c : ℤ) :: coeffs P n (l + 1) (c * (P.p + l * P.q) / (P.q * (l + 1)))

/-- All errors are at most `R`. -/
def maxRad (R : ℕ) : List Ball → Bool
  | [] => true
  | b :: l => Nat.ble b.rad R && maxRad R l

/-- `∑ a_i b_i`. -/
def dot : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

/-- The list of the products `a_i b_i`. -/
def pmul : List ℤ → List ℤ → List ℤ
  | a :: as, b :: bs => a * b :: pmul as bs
  | _, _ => []

/-- `∑ |a_i|`. -/
def l1 : List ℤ → ℕ
  | [] => 0
  | a :: as => a.natAbs + l1 as

/-- The numbers `∑_a q_a m_{l+a}` for `l < n`. -/
def rows (q : List ℤ) : ℕ → List ℤ → List ℤ
  | 0, _ => []
  | n + 1, m => dot q m :: rows q n m.tail

/-- `∑_{i<n} f i`. -/
def sumZ (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumZ f n + f n

/-- `f i` holds for all `i < n`. -/
def allB (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allB f n

/-- The data of a certificate. `Q` are the coefficients of the test vectors, `steps` is the largest
index of the recursion, `M` the number of terms of the series, `R` a bound for the errors of the
moments, `g` and `tr` a bound for the matrix of the scalar products and for the trace. The bounds
for the eigenvalues have the scale `K`. -/
structure Cert extends Params where
  steps : ℕ
  M : ℕ
  R : ℕ
  Q : List (List ℤ)
  g : ℕ
  tr : ℕ
  K : ℕ
  r : ℕ

namespace Cert

/-- The approximations of the moments. -/
def balls (C : Cert) : List Ball := moms C.toParams C.steps 0 ⟨C.S, 0⟩ C.be C.bo

/-- Their integers. -/
def mids (C : Cert) : List ℤ := C.balls.map Ball.mid

/-- The coefficients of the finite sum. -/
def cs (C : Cert) : List ℤ := coeffs C.toParams C.M 0 C.Sc

/-- `B_{il} ≈ ⟨f_l, e_i⟩`. -/
def B (C : Cert) : List (List ℤ) := C.Q.map fun q => rows q C.M C.mids

/-- `d_l B_{il}`. -/
def V (C : Cert) : List (List ℤ) := C.B.map fun b => pmul C.cs b

/-- The matrix of the scalar products `⟨e_i, e_j⟩`. -/
def gram (C : Cert) : List (List ℤ) := C.Q.map fun q => C.B.map fun b => dot q b

/-- The matrix of the finite sums `∑_{l<M} d_l ⟨f_l, e_i⟩ ⟨f_l, e_j⟩`. -/
def form (C : Cert) : List (List ℤ) := C.V.map fun v => C.B.map fun b => dot v b

/-- `∑_a |q_{ia}|`. -/
def nQ (C : Cert) : List ℕ := C.Q.map l1

/-- `∑_l d_l |B_{il}|`. -/
def nV (C : Cert) : List ℕ := C.V.map l1

/-- An entry of a matrix. -/
def entry (A : List (List ℤ)) (i j : ℕ) : ℤ := (A.getD i []).getD j 0

/-- The bound for the error of `gram`. -/
def errG (C : Cert) (i j : ℕ) : ℕ := C.R * (C.nQ.getD i 0 * C.nQ.getD j 0)

/-- The bound for the error of `form`. -/
def errA (C : Cert) (i j : ℕ) : ℕ :=
  C.R * (C.nQ.getD j 0 * C.nV.getD i 0 + C.nQ.getD i 0 * C.nV.getD j 0) +
    C.R * C.R * (C.nQ.getD i 0 * C.nQ.getD j 0) * l1 C.cs

/-- The entry `u ⟨e_i, e_j⟩ - (finite sum)` of the matrix that has to be positive. -/
def cell (C : Cert) (u : ℕ) (i j : ℕ) : ℤ :=
  ((C.Sc * C.S * u : ℕ) : ℤ) * entry C.gram i j - (C.K : ℤ) * entry C.form i j

/-- The bound for the error of `cell`. -/
def errC (C : Cert) (u : ℕ) (i j : ℕ) : ℕ := C.Sc * C.S * u * C.errG i j + C.K * C.errA i j

/-- The number of test vectors. -/
def m (C : Cert) : ℕ := C.Q.length

/-- The conditions on the sizes of the lists, the errors of the moments and the signs. -/
def check0 (C : Cert) : Bool :=
  Nat.blt 0 C.p && Nat.blt 0 C.q && Nat.blt 0 C.ad && Nat.blt 0 C.S && Nat.blt 0 C.Sc &&
    Nat.blt 0 C.K && Nat.blt 0 C.g && maxRad C.R C.balls &&
    C.Q.all fun q => Nat.ble (q.length + C.M) (C.steps + 2) && Nat.ble q.length C.M

/-- The matrix of the scalar products is at most `g`. -/
def checkG (C : Cert) : Bool :=
  allB (fun i => decide
    (sumZ (fun j => (((entry C.gram i j).natAbs + C.errG i j : ℕ) : ℤ)) C.m ≤ C.g)) C.m

/-- The trace of the finite sum is at least `tr`. -/
def checkT (C : Cert) : Bool :=
  decide ((C.tr : ℤ) ≤ sumZ (fun i => entry C.form i i - C.errA i i) C.m)

/-- The lower bound `lo` for the eigenvalue with the number `n`. -/
def checkLo (C : Cert) (n lo : ℕ) : Bool :=
  Nat.blt n C.m && allB (fun i => decide (0 < sumZ (fun j => cond (Nat.beq i j)
    (-C.cell lo i j - C.errC lo i j)
    (-(((C.cell lo i j).natAbs + C.errC lo i j : ℕ) : ℤ))) (n + 1))) (n + 1)

/-- The number that belongs to the pair `i`, `j` for the upper bound: the conditions
`⟨e_i, u⟩ = 0` for `i < n` allow to add `r` for each of the indices that is smaller than `n`. -/
def pen (C : Cert) (n mu i j : ℕ) : ℕ :=
  mu + cond (Nat.blt i n) C.r 0 + cond (Nat.blt j n) C.r 0

/-- The upper bound `mu` for the part in the span of the test vectors. -/
def checkUp (C : Cert) (n mu : ℕ) : Bool :=
  Nat.ble n C.m && allB (fun i => decide (0 ≤ sumZ (fun j => cond (Nat.beq i j)
    (C.cell (C.pen n mu i j) i j - C.errC (C.pen n mu i j) i j)
    (-(((C.cell (C.pen n mu i j) i j).natAbs + C.errC (C.pen n mu i j) i j : ℕ) : ℤ))) C.m)) C.m

/-- All conditions, for a list of pairs `(lo, mu)` for `n, n + 1, …`. -/
def checkAll (C : Cert) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, b :: l => C.checkLo n b.1 && C.checkUp n b.2 && C.checkAll (n + 1) l

/-- The complete check. -/
def check (C : Cert) (l : List (ℕ × ℕ)) : Bool :=
  C.check0 && C.checkG && C.checkT && C.checkAll 0 l

end Cert

end KernelCertificates
