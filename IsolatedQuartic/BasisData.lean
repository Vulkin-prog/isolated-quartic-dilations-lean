module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Signed dilations, ternary moments and a coupling of prime windows

The definitions are repeated in the independent statement file. This module
keeps the import order and compiler-generated proof names consistent.
-/

open Finset Filter
open scoped Classical Topology
noncomputable section
namespace IsolatedQuartic
@[expose] public section
variable {S : Set ℕ} {a b : Row}
variable {n m k l p q r s z X x y w M i j u v J : ℕ} {F E P : Finset ℕ}
variable {H : ℕ → ℝ} {f : ℕ → Bool → ℕ}

/-- A residue and a positive period, both in the n-coordinate. -/
abbrev Row := ℕ × ℕ

/-- The four ordered affine forms in Theorem 1.1. -/
def site (n : ℕ) (i : Fin 4) :=
  if i.val = 0 then n else if i.val = 1 then n+1 else if i.val = 2 then 3*n+1 else 3*n+2

/-- Linear coefficient of a site. -/
def speed (i : Fin 4) : ℕ := if i.val < 2 then 1 else 3

/-- A pair of rows at each of eight seeds. The second residue in a pair
is the reflection of the first under n ↦ −1−n. -/
def rows : List Row :=
  [(70,192),(73,192),(118,192),(121,192),(28,288),(124,288),(163,288),(259,288),
   (25,384),(190,384),(193,384),(358,384),(22,576),(214,576),(361,576),(553,576)]

/-- A row contains all nonnegative representatives of this residue class. -/
def inRow (m : ℕ) (a : Row) : Prop := m % a.2 = a.1

/-- Membership before excluding further primes. -/
def base (m : ℕ) : Prop := ∃ a ∈ rows, inRow m a

/-- Removed part of a site on this template, always 1, 2 or 4. -/
def den (a : Row) (i : Fin 4) : ℕ :=
  if site a.1 i % 4 = 0 then 4 else if site a.1 i % 2 = 0 then 2 else 1

/-- Free part of the site at the start of the template. -/
def headU (a : Row) (i : Fin 4) := site a.1 i / den a i

/-- Increment of the free part from one row occurrence to the next. -/
def incU (a : Row) (i : Fin 4) := speed i * a.2 / den a i

/-- Exact arithmetic conditions before the optional prime sieve. -/
def validRow (a : Row) : Prop :=
  0 < a.1 ∧ a.1 < a.2 ∧ a.2 ∣ 1152 ∧ (a.2-1-a.1,a.2) ∈ rows ∧
  den a 0 * den a 1 * den a 2 * den a 3 = 8 ∧
  ∀ i, den a i * headU a i = site a.1 i ∧ den a i * incU a i = speed i * a.2 ∧
    0 < headU a i ∧ 0 < incU a i ∧ (headU a i).Coprime 6 ∧ 6 ∣ incU a i

/-- Distinct labels cannot meet since their initial offsets disagree
modulo the gcd of their two increments. -/
def disjointRow (a b : Row) : Prop :=
  ∀ i j, (a = b ∧ i = j) ∨
    headU a i % Nat.gcd (incU a i) (incU b j) ≠ headU b j % Nat.gcd (incU a i) (incU b j)

/-- Decidable finite validation of a row. -/
instance decRow (a : Row) : Decidable (validRow a) := by unfold validRow; infer_instance

/-- Decidable finite disjointness check. -/
instance decDisjoint (a b : Row) : Decidable (disjointRow a b) := by
  unfold disjointRow
  infer_instance

/-- The selected primes need not form a finite set. -/
def primeSet (S : Set ℕ) := 2 ∈ S ∧ 3 ∈ S ∧ ∀ p ∈ S, Nat.Prime p

/-- All four arguments together. -/
def D (n : ℕ) := n*(n+1)*((3*n+1)*(3*n+2))

/-- The improved support, prior to choosing any random labels. -/
def admissible (S : Set ℕ) (n : ℕ) : Prop :=
  base n ∧ ∀ p ∈ S, 5 ≤ p → ¬p ∣ D n

/-- The free part retains all prime factors outside S with multiplicity. -/
def free (S : Set ℕ) (n : ℕ) :=
  (n.primeFactorsList.filter (fun p => decide (p ∉ S))).prod

/-- Sign supplied by the removed prime factors, including multiplicity. -/
def mark (S : Set ℕ) (n : ℕ) :=
  (-1:ℤ)^(n.primeFactorsList.filter (fun p => decide (p ∈ S))).length

/-- Signed multiplicative extension of the labels after normalisation at 1. -/
def liftX (S : Set ℕ) (label : ℕ → ℤ) (n : ℕ) :=
  label 1 * mark S n * label (free S n)

/-- The undisplaced four-site product. -/
def Q (x : ℕ → ℤ) (m : ℕ) :=
  x (site m 0) * x (site m 1) * x (site m 2) * x (site m 3)

/-- Sign attached to an individual column by the removed factor. -/
def colSign (a : Row) (i : Fin 4) : ℤ := if den a i = 2 then -1 else 1

/-- Preimages of a free integer in the selected rows. -/
def origin (S : Set ℕ) (u : ℕ) (z : ℕ × Fin 4) :=
  admissible S z.1 ∧ free S (site z.1 z.2) = u

/-- Fill the remaining singleton labels by a separate function. -/
def labels (S : Set ℕ) (v : ℕ → Fin 4 → ℤ) (single : ℕ → ℤ) (u : ℕ) :=
  if h : ∃ z, origin S u z then v h.choose.1 h.choose.2 else single u

/-- Three arbitrary signs and a prescribed corrected product. -/
def frame (b a c d : ℤ) (i : Fin 4) :=
  if i.val = 0 then a else if i.val = 1 then c else if i.val = 2 then d else -b*a*c*d

/-- A predicate that depends only on the residue class modulo M. -/
def periodic (M : ℕ) (P : ℕ → Prop) := ∀ n m, n ≡ m [MOD M] → (P n ↔ P m)

/-- Number of accepted representatives between zero and N minus one. -/
def hits (N : ℕ) (P : ℕ → Prop) := #{n ∈ range N | P n}

/-- Admissible large primes. -/
def large (p : ℕ) := p.Prime ∧ 5≤p

/-- Modulus for the finite sieve. -/
def period (S : Finset ℕ) := 1152 * ∏ p ∈ S, p

/-- Test obtained by restricting the large-prime conditions to S. -/
def sift (S : Finset ℕ) (n : ℕ) :=
  base n ∧ ∀ p ∈ S, ¬p∣D n

/-- Large primes retained through a finite threshold. -/
def primesTo (S : Set ℕ) (z : ℕ) := (range (z+1)).filter (fun p => p ∈ S ∧ large p)

/-- Local density multiplied over the finite prime range. -/
def productTo (S : Set ℕ) (z : ℕ) :=
  (5/96:ℝ)*∏ p ∈ primesTo S z, (1-4/(p:ℝ))

/-- A decidable version for the kernel computation of the period count. -/
def accepted (n : ℕ) := rows.any (fun a => n%a.2 == a.1)

/-- Reciprocal contribution of an extra sieve prime. -/
def fee (S : Set ℕ) (p : ℕ) : ℝ := if p ∈ S ∧ large p then 1/p else 0

/-- Reciprocal tail after sieving all selected primes through z. -/
def leftover (S : Set ℕ) (z : ℕ) := (∑' p, fee S p) - ∑ p ∈ range (z+1), fee S p

/-- The limit of (5/96) times the product of (1−4/p) over the extra primes. -/
def density (S : Set ℕ) := ⨅ z, productTo S z

/-- Positive arguments up to X among values of a function f. -/
def multiples (f : ℕ → ℕ) (X p : ℕ) := (Icc 1 X).filter (fun n => p ∣ f n)

/-- The selected primes above z, up to the largest site in this prefix. -/
def remaining (S : Set ℕ) (X z : ℕ) :=
  primesTo S (3*X+2) \ primesTo S z

/-- Count on {1,…,X}, equivalently on {0,…,X} since zero is excluded. -/
def countA (S : Set ℕ) (X : ℕ) := hits (X+1) (admissible S)

/-- Truncation of the earlier density (equation (1) of Theorem 1.1). -/
def publishedTo (S : Set ℕ) (z : ℕ) :=
  (1/132:ℝ)*∏ p ∈ (primesTo S z).erase 11, (1-4/(p:ℝ))

/-- The factor 11 was already handled by the old periodic mask. -/
def gain (S : Set ℕ) : ℝ := if 11 ∈ S then 35/8 else 55/8

/-- Restrict a predicate to a residue class. -/
def masked (q r : ℕ) (P : ℕ → Prop) (n : ℕ) := P n ∧ n ≡ r [MOD q]

/-- Proportion computed on a full common period with a finite sieve. -/
def classTo (S : Set ℕ) (q r z : ℕ) : ℝ :=
  let F := primesTo S z
  (hits (period F*q) (masked q r (sift F)):ℝ)/(period F*q:ℕ)

/-- Density as the limit of finite sieves in this class, relative to all integers. -/
def classDensity (S : Set ℕ) (q r : ℕ) := ⨅ z, classTo S q r z

/-- Position in a progression of four integer points. -/
def among (r d x : ℤ) := ∃ i : ℤ, 0 ≤ i ∧ i ≤ 3 ∧ x = r + d*i

/-- Actual product at displacement h. Use on rows with both last arguments
positive. -/
def shifted (x : ℕ → ℤ) (n : ℕ) (h : ℤ) :=
  x n * x (n+1) * x (3*(n:ℤ)+h+1).toNat * x (3*(n:ℤ)+h+2).toNat

/-- Coordinate sign of a Boolean choice. -/
def sign (x : Bool) : ℝ := if x then 1 else -1

/-- Law on the four labels before restoring the stripped sign product −1. -/
def block (t : ℝ) (a b c d : Bool) : ℝ :=
  (1-t*(sign a*sign b*sign c*sign d))/16

/-- How many of the retained supported parts can occur at a fixed free label? -/
def load (E : Finset ℕ) (X u : ℕ) := #{d ∈ E | u*d ≤ X}

/-- The three-adic norm of a nonnegative integer, with value zero at zero. -/
def adic (n : ℕ) : ℝ := if n = 0 then 0 else (1/3:ℝ)^(n.factorization 3)

/-- c raised to the truncated three-adic valuation. -/
def bump (c : ℝ) (r n : ℕ) := c^(if n=0 then r else min r (n.factorization 3))

/-- Average over one complete ternary digit box of depth t. -/
def box (f : ℕ → ℝ) (t : ℕ) := (∑ n ∈ range (3^t), f n)/(3:ℝ)^t

/-- Average over successively longer prefixes of ternary digits. -/
def clockMean (f : ℕ → ℝ) (a : ℝ) := Tendsto (box f) atTop (𝓝 a)

/-- Carry to the next digit on the unique nonunit branch. -/
def carry (x : ℕ) := (x+2)/3

/-- The two sites agree through r digits, but not through r+1. -/
def depth (r x y : ℕ) := x ≡ y [MOD 3^r] ∧ ¬x ≡ y [MOD 3^(r+1)]

/-- Pair weight with a possible bonus on the shared initial digits. -/
def pair (c : ℝ) (r x y n : ℕ) := bump c r (n+x) * adic (n+x) * adic (n+y)

/-- The ordinary two-site expectation. -/
def phi (r : ℕ) : ℝ := 9/13-(5/26)*(1/27:ℝ)^r

/-- The same pair with the fourth-power compensation on the shared digits. -/
def psi (r : ℕ) : ℝ := (5/6)*3^r-1/3

/-- Four-site weight with the bonus truncated at r on the first site. -/
def quartet (r x y z w n : ℕ) :=
  pair 81 r x y n * (adic (n+z)*adic (n+w))

/-- Sites occur in two classes of two at the first differing digit. -/
def twinValue (r : ℕ) : ℝ := (5/13)*(1-(1/27:ℝ)^r)

/-- One close pair and two singletons at the first differing digit. -/
def closeValue (r : ℕ) : ℝ := (5/6)*(3^r-1)

/-- The effect of l common digits on the expectation. -/
def restore (l : ℕ) (a : ℝ) := 1+(1/3:ℝ)^l*(a-1)

/-- An arithmetic valuation, used only inside a product vanishing at a zero argument. -/
def val (n : ℕ) := n.factorization 3

/-- The factor 3^(4m−Σv) after ordering the coefficients so that the last
two weights have valuation r and the first two have valuation zero. -/
def clock (r x y z w n : ℕ) :=
  let m := min (min (val (n+x)) (val (n+y))) (min (val (n+z)+r) (val (n+w)+r))
  (81:ℝ)^m * adic (n+x) * adic (n+y) * (adic (n+z)*adic (n+w))

/-- Possible residues for a prime at position i. -/
def possible (M i : ℕ) := (range M).filter fun r => (r+i).Coprime M

/-- Sieve the entire window from offset zero through offset J. -/
def candidates (M J : ℕ) := (range (J+1)).biUnion (possible M)

/-- A residue table with two distinct safe targets per possible source,
all targets different globally. -/
def reserved (M J : ℕ) (f : ℕ → Bool → ℕ) :=
  (∀ r ∈ candidates M J, ∀ b, f r b < M ∧ f r b ∉ candidates M J) ∧
  ∀ r ∈ candidates M J, ∀ s ∈ candidates M J, ∀ b c, f r b = f s c → r=s ∧ b=c

/-- All arithmetic constraints on the unidirectional pairing. A lower
source goes forward and an upper one backward. -/
def edge (X q M : ℕ) (f : ℕ → Bool → ℕ) (n v : ℕ) :=
  X < v ∧ v ≤ 2*X ∧ v ≡ n [MOD q] ∧
  v%M=f (n%M) (decide (n+q*M ≤ 2*X)) ∧
  (if n+q*M ≤ 2*X then n ≤ v ∧ v < n+q*M else v ≤ n ∧ n < v+q*M)

/-- Only sources inside the dyadic interval enter the matching. -/
def directed (X q M J : ℕ) (f : ℕ → Bool → ℕ) (n v : ℕ) :=
  X < n ∧ n ≤ 2*X ∧ n%M ∈ candidates M J ∧ edge X q M f n v

/-- Relation obtained by adjoining the inverse edges. -/
def matched (X q M J : ℕ) (f : ℕ → Bool → ℕ) (n v : ℕ) :=
  directed X q M J f n v ∨ directed X q M J f v n

/-- Swap all partners and fix every other integer. -/
def exchange (X q M J : ℕ) (f : ℕ → Bool → ℕ) (n : ℕ) :=
  if h : ∃ v, matched X q M J f n v then h.choose else n

/-- A permutation preserving the interval and the modulus and separating
the two entire prime windows. -/
def couples (X q J : ℕ) (H : ℝ) :=
  ∃ σ : ℕ → ℕ, Function.Involutive σ ∧ (Ioc X (2*X)).image σ = Ioc X (2*X) ∧
  ∀ n ∈ Ioc X (2*X), σ n ≡ n [MOD q] ∧ |(σ n:ℝ)-n| ≤ H ∧
    ∀ i ≤ J, ∀ j ≤ J, (n+i).Prime → ¬(σ n+j).Prime

end
end IsolatedQuartic
end
