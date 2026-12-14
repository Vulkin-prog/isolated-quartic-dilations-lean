module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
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

The independent statement file uses Mathlib only.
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

/-- Nonnegative mass one. -/
def law {G : Type} [Fintype G] (μ : G → ℝ) := (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x=1

/-- Uniform probability. -/
def flat {G : Type} [Fintype G] (_ : G) := (Fintype.card G:ℝ)⁻¹

/-- Scalar average at a translated point. -/
def smooth {G : Type} [AddCommGroup G] [Fintype G] (μ g : G → ℝ) (t : G) :=
  ∑ u, μ u * g (t+u)

/-- Zeroth-order functional, real part of the uniform mean. -/
def anchor {G : Type} [Fintype G] (f : G → ℂ) := ∑ t, flat t * (f t).re

/-- Opposite faces with one extra conjugation on the second face. -/
def faces {G : Type} [AddCommGroup G] (f : G → ℂ) (u v t : G) :=
  f (t+u) * starRingEnd ℂ (f (t+v))

/-- One step averaging a pair of faces against two independent copies. -/
def step {G : Type} [AddCommGroup G] [Fintype G] (μ : G → ℝ)
    (F : (G → ℂ) → ℝ) (f : G → ℂ) :=
  ∑ u, ∑ v, μ u*μ v*F (faces f u v)

/-- Raw 2^s-th power, written by summing the two faces recursively. -/
def boxes {G : Type} [AddCommGroup G] [Fintype G] (P : List (G → ℝ)) :=
  P.foldr step anchor

/-- Total prime-factor count with multiplicity. -/
def omegaN (n : ℕ) := n.primeFactorsList.length

/-- The Liouville function on positive integers. -/
def liouville (n : ℕ) : ℤ := (-1)^omegaN n

/-- The mass assigned to each erroneous integer of a prescribed stratum. -/
def defectFee (g : ℕ → ℤ) (r n : ℕ) : ℝ :=
  if omegaN n = r ∧ g n ≠ liouville n then 1/(n:ℝ) else 0

/-- Exact signed dilation for each prime in S. -/
def dilates (S : Set ℕ) (g : ℕ → ℤ) :=
  ∀ p ∈ S, ∀ n : ℕ, 0 < n → g (p*n) = -g n

/-- All sixteen reflected progressions meet the arithmetic conditions. -/
theorem Results.rows_valid : ∀ a ∈ rows, validRow a := by sorry

/-- The 64 affine progressions of labels are pairwise disjoint. -/
theorem Results.rows_disjoint : ∀ a ∈ rows, ∀ b ∈ rows, disjointRow a b := by sorry

/-- The infinite progressions of free labels are pairwise disjoint, including
two distinct sites within one row and two different occurrences of one site. -/
theorem Results.unique_label (ha : a ∈ rows) (hb : b ∈ rows) (i j : Fin 4)
    (h : headU a i + incU a i*k = headU b j + incU b j*l) :
    a = b ∧ i = j ∧ k = l := by sorry

/-- Stripping selected prime factors commutes with the other prime dilations. -/
theorem Results.free_prime (hp : p.Prime) (hn : 0 < n) :
    free S (p*n) = if p ∈ S then free S n else p * free S n := by sorry

/-- Every sign assignment gives a normalised sequence with all exact
dilations, before any use of probability. -/
theorem Results.signed_lift (hs : primeSet S) (label : ℕ → ℤ) (hl : ∀ i, (label i)^2 = 1) :
    liftX S label 1 = 1 ∧ (∀ n, (liftX S label n)^2 = 1) ∧
    ∀ p ∈ S, ∀ n : ℕ, 0 < n → liftX S label (p*n) = -liftX S label n := by sorry

/-- No change is made to an S-free integer. -/
theorem Results.no_selected (hn : 0 < n) (h : ∀ p ∈ S, ¬p ∣ n) :
    free S n = n ∧ mark S n = 1 := by sorry

/-- A site and its row have a unique inverse on the entire sieved support. -/
theorem Results.disjoint_free (hs : primeSet S) (hn : admissible S n) (hm : admissible S m)
    (i j : Fin 4) (h : free S (site n i) = free S (site m j)) :
    n = m ∧ i = j := by sorry

/-- Exactly three copies of 2 are removed, counting multiplicity. -/
theorem Results.sign_correction (hs : primeSet S) (hn : admissible S n) : Q (mark S) n = -1 := by sorry

/-- Simultaneous deterministic interpolation on the full sieved set. The
first three free signs at every row and all singleton labels are arbitrary. -/
theorem Results.program (hs : primeSet S) (b a c d single : ℕ → ℤ)
    (hb : ∀ n, (b n)^2 = 1) (ha : ∀ n, (a n)^2 = 1) (hc : ∀ n, (c n)^2 = 1)
    (hd : ∀ n, (d n)^2 = 1) (hu : ∀ n, (single n)^2 = 1) :
    let v := fun n => frame (b n) (a n) (c n) (d n)
    let x := liftX S (labels S v single)
    x 1 = 1 ∧ (∀ n, (x n)^2 = 1) ∧
    (∀ p ∈ S, ∀ n : ℕ, 0 < n → x (p*n) = -x n) ∧
    ∀ n, admissible S n → Q x n = b n := by sorry

/-- All primes at least five, including 11, exclude exactly four classes. -/
theorem Results.four_count (hp : p.Prime) (hl : 5 ≤ p) :
    #{n ∈ range p | p ∣ D n} = 4 := by sorry

/-- Exactly sixty base residues occur in one period. -/
theorem Results.hits_base : hits 1152 (sift ∅) = 60 := by sorry

/-- Count over a common period of the finite sieve. -/
theorem Results.count_product {S : Finset ℕ} (hs : ∀ p ∈ S, large p) :
    hits (period S) (sift S) = 60 * ∏ p ∈ S, (p-4) := by sorry

/-- A uniform bound on the loss from a further prime. -/
theorem Results.loss_prime (hp : p.Prime) (X : ℕ) :
    (#(multiples D X p):ℝ) ≤ (8*X+4)*(1/(p:ℝ)) := by sorry

/-- The normalized error is bounded uniformly in X by a reciprocal tail. -/
theorem Results.sieve_error (hs : primeSet S) (hf : Summable (fee S)) (z : ℕ) (hx : 0 < X) :
    let b := (hits (X+1) (sift (primesTo S z)):ℝ)/X
    b - 12*leftover S z ≤ (countA S X:ℝ)/X ∧ (countA S X:ℝ)/X ≤ b := by sorry

/-- The mask before any extra sieving has density 5/96. -/
theorem Results.base_density :
    Tendsto (fun X : ℕ => (hits (X+1) base:ℝ)/X) atTop (𝓝 (5/96)) := by sorry

/-- The density formula for the new support, including infinite S. -/
theorem Results.natural_density (hs : primeSet S) (hf : Summable (fee S)) :
    Tendsto (fun X : ℕ => (countA S X:ℝ)/X) atTop (𝓝 (density S)) := by sorry

/-- Lower bound by one finite product and the reciprocal tail. -/
theorem Results.density_floor (hs : Summable (fee S)) (z : ℕ) :
    productTo S z * (1-4*leftover S z) ≤ density S := by sorry

/-- Strict positivity of the infinite product. -/
theorem Results.positive_density (hs : Summable (fee S)) : 0 < density S := by sorry

/-- Exact improvement at each cutoff from 11 on. -/
theorem Results.gain_finite (S : Set ℕ) (hz : 11 ≤ z) :
    productTo S z = gain S * publishedTo S z := by sorry

/-- The exact gain survives passage to an infinite product. -/
theorem Results.previous_limit (S : Set ℕ) :
    Tendsto (publishedTo S) atTop (𝓝 (density S / gain S)) := by sorry

/-- The new limit is strictly larger for every reciprocal-summable S. -/
theorem Results.improvement (hf : Summable (fee S)) : density S / gain S < density S := by sorry

/-- The sixteen progressions come in reflected pairs. -/
theorem Results.base_mirror (h : 1152 ∣ n+m+1) (hn : base n) : base m := by sorry

/-- Equal counts on a common period, with no coprimality condition on q. -/
theorem Results.masked_eq (hf : ∀ p ∈ F, large p) (h : q ∣ r+s+1) :
    hits (period F*q) (masked q r (sift F)) = hits (period F*q) (masked q s (sift F)) := by sorry

/-- The density exists in every fixed residue class, including for infinite S. -/
theorem Results.masked_density (hs : primeSet S) (hf : Summable (fee S)) (hq : 0 < q) (r : ℕ) :
    Tendsto (fun X : ℕ => (hits (X+1) (masked q r (admissible S)):ℝ)/X)
      atTop (𝓝 (classDensity S q r)) := by sorry

/-- Equal densities in any two reflected classes. -/
theorem Results.reflected_density (S : Set ℕ) (h : q ∣ r+s+1) :
    classDensity S q r = classDensity S q s := by sorry

/-- No prime outside S can identify the two free labels of n and pn. -/
theorem Results.outside (hp : p.Prime) (he : p ∉ S) (hn : 0 < n) :
    free S n < free S (p*n) := by sorry

/-- In coordinates opposite to the roots in 3n, only the unshifted
configuration of distinct roots can be a progression. -/
theorem Results.isolates {h r d : ℤ} (hd : 0 < d)
    (hu : h ≠ -2 ∧ h ≠ -1 ∧ h ≠ 1 ∧ h ≠ 2)
    (h₀ : among r d 0) (h₃ : among r d 3)
    (h₁ : among r d (h+1)) (h₂ : among r d (h+2)) :
    h = 0 ∧ r = 0 ∧ d = 1 := by sorry

/-- Repeated roots give four exact binary products. -/
theorem Results.repeated (x : ℕ → ℤ) (hx : ∀ i, (x i)^2 = 1)
    (hx₃ : ∀ i, 0 < i → x (3*i) = -x i) (hn : 0 < n) :
    -shifted x n (-2) = x (n+1)*x (3*n-1) ∧
    -shifted x n (-1) = x (n+1)*x (3*n+1) ∧
    -shifted x n 1 = x n*x (3*n+2) ∧
    -shifted x n 2 = x n*x (3*n+4) := by sorry

/-- If two affine lines agree twice they agree at every real argument. -/
theorem Results.agree_twice {a b c d t u : ℝ} (h : t ≠ u) (ht : a*t+b=c*t+d)
    (hu : a*u+b=c*u+d) : a=c ∧ b=d := by sorry

/-- Nonnegative for every prescribed row mean in the closed interval. -/
theorem Results.valid_block {t : ℝ} (ht : |t| ≤ 1) (a b c d : Bool) :
    0 ≤ block t a b c d := by sorry

/-- Every triple is exactly fair, including at the two endpoint laws. -/
theorem Results.proper (t : ℝ) (a b c : Bool) :
    (∑ d, block t d a b c)=1/8 ∧ (∑ d, block t a d b c)=1/8 ∧
    (∑ d, block t a b d c)=1/8 ∧ (∑ d, block t a b c d)=1/8 := by sorry

/-- The probability and the expected corrected product have no error. -/
theorem Results.block_moment (t : ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, block t a b c d)=1 ∧
    (∑ a, ∑ b, ∑ c, ∑ d, block t a b c d * (-(sign a*sign b*sign c*sign d)))=t := by sorry

/-- Simultaneous reversal preserves the block, for all choices of the mean. -/
theorem Results.flip (t : ℝ) (a b c d : Bool) :
    block t (!a) (!b) (!c) (!d) = block t a b c d := by sorry

/-- The first influence bound admits an exact floor-sum version. -/
theorem Results.influence_identity (hE : ∀ d ∈ E, 0 < d) (X : ℕ) :
    (∑ u ∈ Icc 1 X, (load E X u:ℝ)^2) =
      ∑ d ∈ E, ∑ e ∈ E, ((X / max d e:ℕ):ℝ) := by sorry

/-- Uniform estimate for an arbitrary finite collection of supported parts. -/
theorem Results.influence (hE : ∀ d ∈ E, 0 < d) (X : ℕ) :
    (∑ u ∈ Icc 1 X, (load E X u:ℝ)^2) ≤ (X:ℝ)*(∑ d ∈ E, 1/Real.sqrt d)^2 := by sorry

/-- The quadratic annihilator at distinct sites 0,h,k,h+k has one free
coordinate. This gives the ratios of all four frequencies. -/
theorem Results.frequencies {a b c d h k : ℝ} (hh : h ≠ 0) (hk : k ≠ 0) (hne : k ≠ h) :
    (a+b+c+d=0 ∧ h*b+k*c+(k+h)*d=0 ∧ h^2*b+k^2*c+(k+h)^2*d=0) ↔
      ∃ s : ℝ, a=(k-h)*s ∧ b=-(k+h)*s ∧ c=(k+h)*s ∧ d=-(k-h)*s := by sorry

/-- Uniform geometric error for one ternary site. -/
theorem Results.single_error (x t : ℕ) :
    |box (fun n => adic (n+x)) t - 3/4| ≤ (1/9:ℝ)^t := by sorry

/-- Exact limiting one-point mean, uniform in the translation at finite depth. -/
theorem Results.single_mean (x : ℕ) : clockMean (fun n => adic (n+x)) (3/4) := by sorry

/-- Any proposed pair formula is certified by a scalar recursion. -/
theorem Results.pair_recursion (c : ℝ) (F : ℕ → ℝ) (h₀ : F 0=1/2)
    (hs : ∀ t, F (t+1)=(2+(c/9)*F t)/3) (h : depth r x y) :
    clockMean (pair c r x y) (F r) := by sorry

/-- Ordinary pair mean in closed form. -/
theorem Results.plain_pair (h : depth r x y) :
    clockMean (fun n => adic (n+x)*adic (n+y)) (phi r) := by sorry

/-- Exact growth on the close, compensated pair. -/
theorem Results.bonus_pair (h : depth r x y) : clockMean (pair 81 r x y) (psi r) := by sorry

/-- Removing common powers of three is exact at the level of digit averages. -/
theorem Results.restored {a : ℝ} (hm : clockMean (quartet r x y z w) a) (l : ℕ) :
    clockMean (quartet (l+r) (3^l*x) (3^l*y) (3^l*z) (3^l*w)) (restore l a) := by sorry

/-- For a difference with valuation l the smaller site valuation is capped at l. -/
theorem Results.cap_min (h : depth l x y) (hx : n+x ≠ 0) (hy : n+y ≠ 0) :
    min (val (n+x)) (val (n+y)) = min (val (n+x)) l := by sorry

/-- At each origin, the entire bonus can be read from just one site. -/
theorem Results.one_site (h : depth (l+r) x y) (hz : x ≡ z [MOD 3^l]) (hw : x ≡ w [MOD 3^l]) :
    clock r x y z w = quartet (l+r) x y z w := by sorry

/-- Evaluation of the full weighted minimum when the primitive residues
occupy three classes. -/
theorem Results.equal_orders (h : depth (r+1) x y) (hz : x%3 ≠ z%3)
    (hw : x%3 ≠ w%3) (hd : z%3 ≠ w%3) (l : ℕ) :
    clockMean (clock (r+1) (3^l*x) (3^l*y) (3^l*z) (3^l*w))
      (restore l (closeValue (r+1))) := by sorry

/-- Evaluation of the full weighted minimum when the primitive residues
occur in two pairs. All four Fourier weights are units. -/
theorem Results.unequal_orders (h₁ : depth (r+1) x y) (h₂ : depth (r+1) z w)
    (hd : x%3 ≠ z%3) (l : ℕ) :
    clockMean (clock 0 (3^l*x) (3^l*y) (3^l*z) (3^l*w))
      (restore l (twinValue (r+1))) := by sorry

/-- The non-decaying term in a close quartet, with its bounded remainder. -/
theorem Results.main_term (l r : ℕ) :
    restore l (closeValue r) =
      (5/6)*(1/3:ℝ)^l*3^r + (1-(11/6)*(1/3:ℝ)^l) := by sorry

/-- At h=1,k=2 the odd primitive weights have magnitude 1,3,3,1.
Both sampling conventions include their common Fourier prefactor 1/27. -/
theorem Results.consecutive :
    clockMean (fun n => (1/27)*clock 1 0 3 1 2 (3*n)) (1/6) ∧
    clockMean (fun n => (1/27)*clock 1 0 3 1 2 n) (5/81) := by sorry

/-- Layer-cake decomposition of a finite ternary valuation. -/
theorem Results.layers (r : ℕ) :
    (3:ℝ)^r = 1+∑ j ∈ range r, 2*(3:ℝ)^j := by sorry

/-- The two singular branches give the coefficient per logarithmic digit.
Here u is 3^v₃(h) and W the periodic fourth-power weight after parity gating. -/
theorem Results.leading_digit (u W : ℝ) (r : ℕ) :
    (5/18)*u^2*W*(2*(2*(3:ℝ)^r / 3^(r+1))) = (10/27)*u^2*W := by sorry

/-- A finite reciprocal mass of any prescribed size, above any lower cutoff. -/
theorem Results.mass (q N : ℕ) : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ q < p) ∧
    (N:ℝ)/2 ≤ ∑ p ∈ P, 1/(p:ℝ) := by sorry

/-- Only the linear lower bound for the reciprocal Euler product is needed. -/
theorem Results.mass_totient (hp : ∀ p ∈ P, Nat.Prime p) :
    ((∏ p ∈ P, p).totient:ℝ) * (1+∑ p ∈ P, 1/(p:ℝ)) ≤ ((∏ p ∈ P, p : ℕ):ℝ) := by sorry

/-- Period M coprime to any prescribed positive modulus and with as small
a totient ratio as desired. -/
theorem Results.thin_period (hq : 0 < q) (L : ℕ) :
    ∃ M, 0 < M ∧ q.Coprime M ∧ L * M.totient ≤ M := by sorry

/-- The union bound also works when the window is longer than the period. -/
theorem Results.candidates_le (hm : 0 < M) (J : ℕ) : #(candidates M J) ≤ (J+1)*M.totient := by sorry

/-- A density bound for the totatives suffices to allocate both directions. -/
theorem Results.reserve (hm : 0 < M) (ht : 3*(J+1)*M.totient ≤ M) :
    ∃ f, reserved M J f := by sorry

/-- Common targets imply the same directional tag. The two sources are then
congruent modulo qM and separated by less than qM. -/
theorem Results.edge_injective (hc : q.Coprime M) (hf : reserved M J f)
    (hn : n%M ∈ candidates M J) (hu : u%M ∈ candidates M J)
    (he : edge X q M f n v) (hd : edge X q M f u v) : n=u := by sorry

/-- A permutation using only disjoint transpositions, even on the last
incomplete period. -/
theorem Results.involutive (hc : q.Coprime M) (hf : reserved M J f) (X : ℕ) :
    Function.Involutive (exchange X q M J f) := by sorry

/-- In a matched pair the two entire windows cannot both contain primes. -/
theorem Results.separate (hq : 0 < q) (hm : 0 < M) (hc : q.Coprime M) (hf : reserved M J f)
    (hx : 2*(q*M) ≤ X) (hn : n ∈ Ioc X (2*X)) (hi : i ≤ J) (hj : j ≤ J)
    (hp : (n+i).Prime) : ¬(exchange X q M J f n+j).Prime := by sorry

/-- Explicit conditions with no remainder or incomplete-cell correction. -/
theorem Results.finite_coupling (hq : 0 < q) (hm : 0 < M) (hc : q.Coprime M)
    (ht : 3*(J+1)*M.totient ≤ M) (hx : 2*(q*M) ≤ X) {H : ℝ} (hh : (q*M:ℕ) ≤ H) :
    couples X q J H := by sorry

/-- Difference of the scalar energies is the spatial variance. -/
theorem Results.variance {G : Type} [AddCommGroup G] [Fintype G] {μ : G → ℝ} (hμ : law μ) (g : G → ℝ) :
    (∑ t, flat t * (smooth μ g t)^2) - (∑ t, flat t * (smooth flat g t)^2) =
      ∑ t, flat t * (smooth μ g t - smooth flat g t)^2 := by sorry

/-- Adjacent directions of the box can always be interchanged. -/
theorem Results.commute_steps {G : Type} [AddCommGroup G] [Fintype G] (μ ν : G → ℝ) (F : (G → ℂ) → ℝ) (f : G → ℂ) :
    step μ (step ν F) f = step ν (step μ F) f := by sorry

/-- Lemma 5.2 with a different probability distribution in every direction,
stated on the raw cube averages. The empty list gives equality. -/
theorem Results.mixed_boxes {G : Type} [AddCommGroup G] [Fintype G] {P : List (G → ℝ)} (hP : ∀ ν ∈ P, law ν) (f : G → ℂ) :
    boxes (List.replicate P.length flat) f ≤ boxes P f := by sorry

/-- The single-law formulation of the paper for any finite abelian group. -/
theorem Results.local_boxes {G : Type} [AddCommGroup G] [Fintype G] {μ : G → ℝ} (hμ : law μ) (s : ℕ) (f : G → ℂ) :
    boxes (List.replicate s flat) f ≤ boxes (List.replicate s μ) f := by sorry

/-- A single error gives divergent reciprocal mass one stratum higher. -/
theorem Results.next_stratum {g : ℕ → ℤ} (hs : ∀ p ∈ S, Nat.Prime p) (hd : dilates S g)
    (hu : ¬Summable (fun p : S => 1/(p.val:ℝ))) (hm : 0 < m) (he : g m ≠ liouville m) :
    ¬Summable (defectFee g (omegaN m+1)) := by sorry

/-- Corollary 6.2 propagates through all later strata. -/
theorem Results.every_later {g : ℕ → ℤ} (hs : ∀ p ∈ S, Nat.Prime p) (hd : dilates S g)
    (hu : ¬Summable (fun p : S => 1/(p.val:ℝ))) (hm : 0 < m)
    (he : g m ≠ liouville m) (hr : omegaN m < r) :
    ¬Summable (defectFee g r) := by sorry

/-- Agreement follows as soon as the finite-mass strata are unbounded. -/
theorem Results.cofinal {g : ℕ → ℤ} (hs : ∀ p ∈ S, Nat.Prime p) (hd : dilates S g)
    (hu : ¬Summable (fun p : S => 1/(p.val:ℝ)))
    (hf : ∀ L : ℕ, ∃ r, L < r ∧ Summable (defectFee g r)) (hm : 0 < m) :
    g m = liouville m := by sorry

/-- Stronger form of Proposition 8.1. The same involution handles every pair
of offsets through a common diverging cutoff, including (0,2). -/
theorem Results.window_coupling (hh : Tendsto H atTop atTop) :
    ∃ B : ℕ → ℕ, Tendsto B atTop atTop ∧
    (∀ d : ℕ, 0 < d → ∀ᶠ X in atTop, d ∣ (B X).factorial) ∧
    ∀ᶠ X in atTop, couples X (B X).factorial (B X) (H X) := by sorry

/-- The uniform-law formulation encoded by two exact finite populations
and a bijection. The second sample is σ(n)+2. -/
theorem Results.prime_coupling (hh : Tendsto H atTop atTop) :
    ∃ Q : ℕ → ℕ, (∀ X, 0 < Q X) ∧ (∀ d : ℕ, 0 < d → ∀ᶠ X in atTop, d ∣ Q X) ∧
    ∀ᶠ X in atTop, ∃ σ : ℕ → ℕ, Function.Involutive σ ∧
      (Ioc X (2*X)).image σ = Ioc X (2*X) ∧
      (Ioc X (2*X)).image (fun n => σ n + 2) = Ioc (X+2) (2*X+2) ∧
      ∀ n ∈ Ioc X (2*X), σ n+2 ≡ n+2 [MOD Q X] ∧ |((σ n+2:ℕ):ℝ)-n-2| ≤ H X ∧
        (n.Prime → ¬(σ n+2).Prime) := by sorry

end
end IsolatedQuartic
end
