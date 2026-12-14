module

public import IsolatedQuartic

/-! # Proofs of the advertised statements -/

open Finset Filter
open scoped Classical Topology
noncomputable section
namespace IsolatedQuartic
@[expose] public section
variable {S : Set ℕ} {a b : Row}
variable {n m k l p q r s z X x y w M i j u v J : ℕ} {F E P : Finset ℕ}
variable {H : ℕ → ℝ} {f : ℕ → Bool → ℕ}

/-- All sixteen reflected progressions meet the arithmetic conditions. -/
theorem Results.rows_valid : ∀ a ∈ rows, validRow a :=
  IsolatedQuartic.rows_valid

/-- The 64 affine progressions of labels are pairwise disjoint. -/
theorem Results.rows_disjoint : ∀ a ∈ rows, ∀ b ∈ rows, disjointRow a b :=
  IsolatedQuartic.rows_disjoint

/-- The infinite progressions of free labels are pairwise disjoint, including
two distinct sites within one row and two different occurrences of one site. -/
theorem Results.unique_label (ha : a ∈ rows) (hb : b ∈ rows) (i j : Fin 4)
    (h : headU a i + incU a i*k = headU b j + incU b j*l) :
    a = b ∧ i = j ∧ k = l :=
  IsolatedQuartic.unique_label ha hb i j h

/-- Stripping selected prime factors commutes with the other prime dilations. -/
theorem Results.free_prime (hp : p.Prime) (hn : 0 < n) :
    free S (p*n) = if p ∈ S then free S n else p * free S n :=
  IsolatedQuartic.free_prime hp hn

/-- Every sign assignment gives a normalised sequence with all exact
dilations, before any use of probability. -/
theorem Results.signed_lift (hs : primeSet S) (label : ℕ → ℤ) (hl : ∀ i, (label i)^2 = 1) :
    liftX S label 1 = 1 ∧ (∀ n, (liftX S label n)^2 = 1) ∧
    ∀ p ∈ S, ∀ n : ℕ, 0 < n → liftX S label (p*n) = -liftX S label n :=
  IsolatedQuartic.signed_lift hs label hl

/-- No change is made to an S-free integer. -/
theorem Results.no_selected (hn : 0 < n) (h : ∀ p ∈ S, ¬p ∣ n) :
    free S n = n ∧ mark S n = 1 :=
  IsolatedQuartic.no_selected hn h

/-- A site and its row have a unique inverse on the entire sieved support. -/
theorem Results.disjoint_free (hs : primeSet S) (hn : admissible S n) (hm : admissible S m)
    (i j : Fin 4) (h : free S (site n i) = free S (site m j)) :
    n = m ∧ i = j :=
  IsolatedQuartic.disjoint_free hs hn hm i j h

/-- Exactly three copies of 2 are removed, counting multiplicity. -/
theorem Results.sign_correction (hs : primeSet S) (hn : admissible S n) : Q (mark S) n = -1 :=
  IsolatedQuartic.sign_correction hs hn

/-- Simultaneous deterministic interpolation on the full sieved set. The
first three free signs at every row and all singleton labels are arbitrary. -/
theorem Results.program (hs : primeSet S) (b a c d single : ℕ → ℤ)
    (hb : ∀ n, (b n)^2 = 1) (ha : ∀ n, (a n)^2 = 1) (hc : ∀ n, (c n)^2 = 1)
    (hd : ∀ n, (d n)^2 = 1) (hu : ∀ n, (single n)^2 = 1) :
    let v := fun n => frame (b n) (a n) (c n) (d n)
    let x := liftX S (labels S v single)
    x 1 = 1 ∧ (∀ n, (x n)^2 = 1) ∧
    (∀ p ∈ S, ∀ n : ℕ, 0 < n → x (p*n) = -x n) ∧
    ∀ n, admissible S n → Q x n = b n :=
  IsolatedQuartic.program hs b a c d single hb ha hc hd hu

/-- All primes at least five, including 11, exclude exactly four classes. -/
theorem Results.four_count (hp : p.Prime) (hl : 5 ≤ p) :
    #{n ∈ range p | p ∣ D n} = 4 :=
  IsolatedQuartic.four_count hp hl

/-- Exactly sixty base residues occur in one period. -/
theorem Results.hits_base : hits 1152 (sift ∅) = 60 :=
  IsolatedQuartic.hits_base

/-- Count over a common period of the finite sieve. -/
theorem Results.count_product {S : Finset ℕ} (hs : ∀ p ∈ S, large p) :
    hits (period S) (sift S) = 60 * ∏ p ∈ S, (p-4) :=
  IsolatedQuartic.count_product hs

/-- A uniform bound on the loss from a further prime. -/
theorem Results.loss_prime (hp : p.Prime) (X : ℕ) :
    (#(multiples D X p):ℝ) ≤ (8*X+4)*(1/(p:ℝ)) :=
  IsolatedQuartic.loss_prime hp X

/-- The normalized error is bounded uniformly in X by a reciprocal tail. -/
theorem Results.sieve_error (hs : primeSet S) (hf : Summable (fee S)) (z : ℕ) (hx : 0 < X) :
    let b := (hits (X+1) (sift (primesTo S z)):ℝ)/X
    b - 12*leftover S z ≤ (countA S X:ℝ)/X ∧ (countA S X:ℝ)/X ≤ b :=
  IsolatedQuartic.sieve_error hs hf z hx

/-- The mask before any extra sieving has density 5/96. -/
theorem Results.base_density :
    Tendsto (fun X : ℕ => (hits (X+1) base:ℝ)/X) atTop (𝓝 (5/96)) :=
  IsolatedQuartic.base_density

/-- The density formula for the new support, including infinite S. -/
theorem Results.natural_density (hs : primeSet S) (hf : Summable (fee S)) :
    Tendsto (fun X : ℕ => (countA S X:ℝ)/X) atTop (𝓝 (density S)) :=
  IsolatedQuartic.natural_density hs hf

/-- Lower bound by one finite product and the reciprocal tail. -/
theorem Results.density_floor (hs : Summable (fee S)) (z : ℕ) :
    productTo S z * (1-4*leftover S z) ≤ density S :=
  IsolatedQuartic.density_floor hs z

/-- Strict positivity of the infinite product. -/
theorem Results.positive_density (hs : Summable (fee S)) : 0 < density S :=
  IsolatedQuartic.positive_density hs

/-- Exact improvement at each cutoff from 11 on. -/
theorem Results.gain_finite (S : Set ℕ) (hz : 11 ≤ z) :
    productTo S z = gain S * publishedTo S z :=
  IsolatedQuartic.gain_finite S hz

/-- The exact gain survives passage to an infinite product. -/
theorem Results.previous_limit (S : Set ℕ) :
    Tendsto (publishedTo S) atTop (𝓝 (density S / gain S)) :=
  IsolatedQuartic.previous_limit S

/-- The new limit is strictly larger for every reciprocal-summable S. -/
theorem Results.improvement (hf : Summable (fee S)) : density S / gain S < density S :=
  IsolatedQuartic.improvement hf

/-- The sixteen progressions come in reflected pairs. -/
theorem Results.base_mirror (h : 1152 ∣ n+m+1) (hn : base n) : base m :=
  IsolatedQuartic.base_mirror h hn

/-- Equal counts on a common period, with no coprimality condition on q. -/
theorem Results.masked_eq (hf : ∀ p ∈ F, large p) (h : q ∣ r+s+1) :
    hits (period F*q) (masked q r (sift F)) = hits (period F*q) (masked q s (sift F)) :=
  IsolatedQuartic.masked_eq hf h

/-- The density exists in every fixed residue class, including for infinite S. -/
theorem Results.masked_density (hs : primeSet S) (hf : Summable (fee S)) (hq : 0 < q) (r : ℕ) :
    Tendsto (fun X : ℕ => (hits (X+1) (masked q r (admissible S)):ℝ)/X)
      atTop (𝓝 (classDensity S q r)) :=
  IsolatedQuartic.masked_density hs hf hq r

/-- Equal densities in any two reflected classes. -/
theorem Results.reflected_density (S : Set ℕ) (h : q ∣ r+s+1) :
    classDensity S q r = classDensity S q s :=
  IsolatedQuartic.reflected_density S h

/-- No prime outside S can identify the two free labels of n and pn. -/
theorem Results.outside (hp : p.Prime) (he : p ∉ S) (hn : 0 < n) :
    free S n < free S (p*n) :=
  IsolatedQuartic.outside hp he hn

/-- In coordinates opposite to the roots in 3n, only the unshifted
configuration of distinct roots can be a progression. -/
theorem Results.isolates {h r d : ℤ} (hd : 0 < d)
    (hu : h ≠ -2 ∧ h ≠ -1 ∧ h ≠ 1 ∧ h ≠ 2)
    (h₀ : among r d 0) (h₃ : among r d 3)
    (h₁ : among r d (h+1)) (h₂ : among r d (h+2)) :
    h = 0 ∧ r = 0 ∧ d = 1 :=
  IsolatedQuartic.isolates hd hu h₀ h₃ h₁ h₂

/-- Repeated roots give four exact binary products. -/
theorem Results.repeated (x : ℕ → ℤ) (hx : ∀ i, (x i)^2 = 1)
    (hx₃ : ∀ i, 0 < i → x (3*i) = -x i) (hn : 0 < n) :
    -shifted x n (-2) = x (n+1)*x (3*n-1) ∧
    -shifted x n (-1) = x (n+1)*x (3*n+1) ∧
    -shifted x n 1 = x n*x (3*n+2) ∧
    -shifted x n 2 = x n*x (3*n+4) :=
  IsolatedQuartic.repeated x hx hx₃ hn

/-- If two affine lines agree twice they agree at every real argument. -/
theorem Results.agree_twice {a b c d t u : ℝ} (h : t ≠ u) (ht : a*t+b=c*t+d)
    (hu : a*u+b=c*u+d) : a=c ∧ b=d :=
  IsolatedQuartic.agree_twice h ht hu

/-- Nonnegative for every prescribed row mean in the closed interval. -/
theorem Results.valid_block {t : ℝ} (ht : |t| ≤ 1) (a b c d : Bool) :
    0 ≤ block t a b c d :=
  IsolatedQuartic.valid_block ht a b c d

/-- Every triple is exactly fair, including at the two endpoint laws. -/
theorem Results.proper (t : ℝ) (a b c : Bool) :
    (∑ d, block t d a b c)=1/8 ∧ (∑ d, block t a d b c)=1/8 ∧
    (∑ d, block t a b d c)=1/8 ∧ (∑ d, block t a b c d)=1/8 :=
  IsolatedQuartic.proper t a b c

/-- The probability and the expected corrected product have no error. -/
theorem Results.block_moment (t : ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, block t a b c d)=1 ∧
    (∑ a, ∑ b, ∑ c, ∑ d, block t a b c d * (-(sign a*sign b*sign c*sign d)))=t :=
  IsolatedQuartic.block_moment t

/-- Simultaneous reversal preserves the block, for all choices of the mean. -/
theorem Results.flip (t : ℝ) (a b c d : Bool) :
    block t (!a) (!b) (!c) (!d) = block t a b c d :=
  IsolatedQuartic.flip t a b c d

/-- The first influence bound admits an exact floor-sum version. -/
theorem Results.influence_identity (hE : ∀ d ∈ E, 0 < d) (X : ℕ) :
    (∑ u ∈ Icc 1 X, (load E X u:ℝ)^2) =
      ∑ d ∈ E, ∑ e ∈ E, ((X / max d e:ℕ):ℝ) :=
  IsolatedQuartic.influence_identity hE X

/-- Uniform estimate for an arbitrary finite collection of supported parts. -/
theorem Results.influence (hE : ∀ d ∈ E, 0 < d) (X : ℕ) :
    (∑ u ∈ Icc 1 X, (load E X u:ℝ)^2) ≤ (X:ℝ)*(∑ d ∈ E, 1/Real.sqrt d)^2 :=
  IsolatedQuartic.influence hE X

/-- The quadratic annihilator at distinct sites 0,h,k,h+k has one free
coordinate. This gives the ratios of all four frequencies. -/
theorem Results.frequencies {a b c d h k : ℝ} (hh : h ≠ 0) (hk : k ≠ 0) (hne : k ≠ h) :
    (a+b+c+d=0 ∧ h*b+k*c+(k+h)*d=0 ∧ h^2*b+k^2*c+(k+h)^2*d=0) ↔
      ∃ s : ℝ, a=(k-h)*s ∧ b=-(k+h)*s ∧ c=(k+h)*s ∧ d=-(k-h)*s :=
  IsolatedQuartic.frequencies hh hk hne

/-- Uniform geometric error for one ternary site. -/
theorem Results.single_error (x t : ℕ) :
    |box (fun n => adic (n+x)) t - 3/4| ≤ (1/9:ℝ)^t :=
  IsolatedQuartic.single_error x t

/-- Exact limiting one-point mean, uniform in the translation at finite depth. -/
theorem Results.single_mean (x : ℕ) : clockMean (fun n => adic (n+x)) (3/4) :=
  IsolatedQuartic.single_mean x

/-- Any proposed pair formula is certified by a scalar recursion. -/
theorem Results.pair_recursion (c : ℝ) (F : ℕ → ℝ) (h₀ : F 0=1/2)
    (hs : ∀ t, F (t+1)=(2+(c/9)*F t)/3) (h : depth r x y) :
    clockMean (pair c r x y) (F r) :=
  IsolatedQuartic.pair_recursion c F h₀ hs h

/-- Ordinary pair mean in closed form. -/
theorem Results.plain_pair (h : depth r x y) :
    clockMean (fun n => adic (n+x)*adic (n+y)) (phi r) :=
  IsolatedQuartic.plain_pair h

/-- Exact growth on the close, compensated pair. -/
theorem Results.bonus_pair (h : depth r x y) : clockMean (pair 81 r x y) (psi r) :=
  IsolatedQuartic.bonus_pair h

/-- Removing common powers of three is exact at the level of digit averages. -/
theorem Results.restored {a : ℝ} (hm : clockMean (quartet r x y z w) a) (l : ℕ) :
    clockMean (quartet (l+r) (3^l*x) (3^l*y) (3^l*z) (3^l*w)) (restore l a) :=
  IsolatedQuartic.restored hm l

/-- For a difference with valuation l the smaller site valuation is capped at l. -/
theorem Results.cap_min (h : depth l x y) (hx : n+x ≠ 0) (hy : n+y ≠ 0) :
    min (val (n+x)) (val (n+y)) = min (val (n+x)) l :=
  IsolatedQuartic.cap_min h hx hy

/-- At each origin, the entire bonus can be read from just one site. -/
theorem Results.one_site (h : depth (l+r) x y) (hz : x ≡ z [MOD 3^l]) (hw : x ≡ w [MOD 3^l]) :
    clock r x y z w = quartet (l+r) x y z w :=
  IsolatedQuartic.one_site h hz hw

/-- Evaluation of the full weighted minimum when the primitive residues
occupy three classes. -/
theorem Results.equal_orders (h : depth (r+1) x y) (hz : x%3 ≠ z%3)
    (hw : x%3 ≠ w%3) (hd : z%3 ≠ w%3) (l : ℕ) :
    clockMean (clock (r+1) (3^l*x) (3^l*y) (3^l*z) (3^l*w))
      (restore l (closeValue (r+1))) :=
  IsolatedQuartic.equal_orders h hz hw hd l

/-- Evaluation of the full weighted minimum when the primitive residues
occur in two pairs. All four Fourier weights are units. -/
theorem Results.unequal_orders (h₁ : depth (r+1) x y) (h₂ : depth (r+1) z w)
    (hd : x%3 ≠ z%3) (l : ℕ) :
    clockMean (clock 0 (3^l*x) (3^l*y) (3^l*z) (3^l*w))
      (restore l (twinValue (r+1))) :=
  IsolatedQuartic.unequal_orders h₁ h₂ hd l

/-- The non-decaying term in a close quartet, with its bounded remainder. -/
theorem Results.main_term (l r : ℕ) :
    restore l (closeValue r) =
      (5/6)*(1/3:ℝ)^l*3^r + (1-(11/6)*(1/3:ℝ)^l) :=
  IsolatedQuartic.main_term l r

/-- At h=1,k=2 the odd primitive weights have magnitude 1,3,3,1.
Both sampling conventions include their common Fourier prefactor 1/27. -/
theorem Results.consecutive :
    clockMean (fun n => (1/27)*clock 1 0 3 1 2 (3*n)) (1/6) ∧
    clockMean (fun n => (1/27)*clock 1 0 3 1 2 n) (5/81) :=
  IsolatedQuartic.consecutive

/-- Layer-cake decomposition of a finite ternary valuation. -/
theorem Results.layers (r : ℕ) :
    (3:ℝ)^r = 1+∑ j ∈ range r, 2*(3:ℝ)^j :=
  IsolatedQuartic.layers r

/-- The two singular branches give the coefficient per logarithmic digit.
Here u is 3^v₃(h) and W the periodic fourth-power weight after parity gating. -/
theorem Results.leading_digit (u W : ℝ) (r : ℕ) :
    (5/18)*u^2*W*(2*(2*(3:ℝ)^r / 3^(r+1))) = (10/27)*u^2*W :=
  IsolatedQuartic.leading_digit u W r

/-- A finite reciprocal mass of any prescribed size, above any lower cutoff. -/
theorem Results.mass (q N : ℕ) : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ q < p) ∧
    (N:ℝ)/2 ≤ ∑ p ∈ P, 1/(p:ℝ) :=
  IsolatedQuartic.mass q N

/-- Only the linear lower bound for the reciprocal Euler product is needed. -/
theorem Results.mass_totient (hp : ∀ p ∈ P, Nat.Prime p) :
    ((∏ p ∈ P, p).totient:ℝ) * (1+∑ p ∈ P, 1/(p:ℝ)) ≤ ((∏ p ∈ P, p : ℕ):ℝ) :=
  IsolatedQuartic.mass_totient hp

/-- Period M coprime to any prescribed positive modulus and with as small
a totient ratio as desired. -/
theorem Results.thin_period (hq : 0 < q) (L : ℕ) :
    ∃ M, 0 < M ∧ q.Coprime M ∧ L * M.totient ≤ M :=
  IsolatedQuartic.thin_period hq L

/-- The union bound also works when the window is longer than the period. -/
theorem Results.candidates_le (hm : 0 < M) (J : ℕ) : #(candidates M J) ≤ (J+1)*M.totient :=
  IsolatedQuartic.candidates_le hm J

/-- A density bound for the totatives suffices to allocate both directions. -/
theorem Results.reserve (hm : 0 < M) (ht : 3*(J+1)*M.totient ≤ M) :
    ∃ f, reserved M J f :=
  IsolatedQuartic.reserve hm ht

/-- Common targets imply the same directional tag. The two sources are then
congruent modulo qM and separated by less than qM. -/
theorem Results.edge_injective (hc : q.Coprime M) (hf : reserved M J f)
    (hn : n%M ∈ candidates M J) (hu : u%M ∈ candidates M J)
    (he : edge X q M f n v) (hd : edge X q M f u v) : n=u :=
  IsolatedQuartic.edge_injective hc hf hn hu he hd

/-- A permutation using only disjoint transpositions, even on the last
incomplete period. -/
theorem Results.involutive (hc : q.Coprime M) (hf : reserved M J f) (X : ℕ) :
    Function.Involutive (exchange X q M J f) :=
  IsolatedQuartic.involutive hc hf X

/-- In a matched pair the two entire windows cannot both contain primes. -/
theorem Results.separate (hq : 0 < q) (hm : 0 < M) (hc : q.Coprime M) (hf : reserved M J f)
    (hx : 2*(q*M) ≤ X) (hn : n ∈ Ioc X (2*X)) (hi : i ≤ J) (hj : j ≤ J)
    (hp : (n+i).Prime) : ¬(exchange X q M J f n+j).Prime :=
  IsolatedQuartic.separate hq hm hc hf hx hn hi hj hp

/-- Explicit conditions with no remainder or incomplete-cell correction. -/
theorem Results.finite_coupling (hq : 0 < q) (hm : 0 < M) (hc : q.Coprime M)
    (ht : 3*(J+1)*M.totient ≤ M) (hx : 2*(q*M) ≤ X) {H : ℝ} (hh : (q*M:ℕ) ≤ H) :
    couples X q J H :=
  IsolatedQuartic.finite_coupling hq hm hc ht hx hh

/-- Difference of the scalar energies is the spatial variance. -/
theorem Results.variance {G : Type} [AddCommGroup G] [Fintype G] {μ : G → ℝ} (hμ : law μ) (g : G → ℝ) :
    (∑ t, flat t * (smooth μ g t)^2) - (∑ t, flat t * (smooth flat g t)^2) =
      ∑ t, flat t * (smooth μ g t - smooth flat g t)^2 :=
  IsolatedQuartic.variance hμ g

/-- Adjacent directions of the box can always be interchanged. -/
theorem Results.commute_steps {G : Type} [AddCommGroup G] [Fintype G] (μ ν : G → ℝ) (F : (G → ℂ) → ℝ) (f : G → ℂ) :
    step μ (step ν F) f = step ν (step μ F) f :=
  IsolatedQuartic.commute_steps μ ν F f

/-- Lemma 5.2 with a different probability distribution in every direction,
stated on the raw cube averages. The empty list gives equality. -/
theorem Results.mixed_boxes {G : Type} [AddCommGroup G] [Fintype G] {P : List (G → ℝ)} (hP : ∀ ν ∈ P, law ν) (f : G → ℂ) :
    boxes (List.replicate P.length flat) f ≤ boxes P f :=
  IsolatedQuartic.mixed_boxes hP f

/-- The single-law formulation of the paper for any finite abelian group. -/
theorem Results.local_boxes {G : Type} [AddCommGroup G] [Fintype G] {μ : G → ℝ} (hμ : law μ) (s : ℕ) (f : G → ℂ) :
    boxes (List.replicate s flat) f ≤ boxes (List.replicate s μ) f :=
  IsolatedQuartic.local_boxes hμ s f

/-- A single error gives divergent reciprocal mass one stratum higher. -/
theorem Results.next_stratum {g : ℕ → ℤ} (hs : ∀ p ∈ S, Nat.Prime p) (hd : dilates S g)
    (hu : ¬Summable (fun p : S => 1/(p.val:ℝ))) (hm : 0 < m) (he : g m ≠ liouville m) :
    ¬Summable (defectFee g (omegaN m+1)) :=
  IsolatedQuartic.next_stratum hs hd hu hm he

/-- Corollary 6.2 propagates through all later strata. -/
theorem Results.every_later {g : ℕ → ℤ} (hs : ∀ p ∈ S, Nat.Prime p) (hd : dilates S g)
    (hu : ¬Summable (fun p : S => 1/(p.val:ℝ))) (hm : 0 < m)
    (he : g m ≠ liouville m) (hr : omegaN m < r) :
    ¬Summable (defectFee g r) :=
  IsolatedQuartic.every_later hs hd hu hm he hr

/-- Agreement follows as soon as the finite-mass strata are unbounded. -/
theorem Results.cofinal {g : ℕ → ℤ} (hs : ∀ p ∈ S, Nat.Prime p) (hd : dilates S g)
    (hu : ¬Summable (fun p : S => 1/(p.val:ℝ)))
    (hf : ∀ L : ℕ, ∃ r, L < r ∧ Summable (defectFee g r)) (hm : 0 < m) :
    g m = liouville m :=
  IsolatedQuartic.cofinal hs hd hu hf hm

/-- Stronger form of Proposition 8.1. The same involution handles every pair
of offsets through a common diverging cutoff, including (0,2). -/
theorem Results.window_coupling (hh : Tendsto H atTop atTop) :
    ∃ B : ℕ → ℕ, Tendsto B atTop atTop ∧
    (∀ d : ℕ, 0 < d → ∀ᶠ X in atTop, d ∣ (B X).factorial) ∧
    ∀ᶠ X in atTop, couples X (B X).factorial (B X) (H X) :=
  IsolatedQuartic.window_coupling hh

/-- The uniform-law formulation encoded by two exact finite populations
and a bijection. The second sample is σ(n)+2. -/
theorem Results.prime_coupling (hh : Tendsto H atTop atTop) :
    ∃ Q : ℕ → ℕ, (∀ X, 0 < Q X) ∧ (∀ d : ℕ, 0 < d → ∀ᶠ X in atTop, d ∣ Q X) ∧
    ∀ᶠ X in atTop, ∃ σ : ℕ → ℕ, Function.Involutive σ ∧
      (Ioc X (2*X)).image σ = Ioc X (2*X) ∧
      (Ioc X (2*X)).image (fun n => σ n + 2) = Ioc (X+2) (2*X+2) ∧
      ∀ n ∈ Ioc X (2*X), σ n+2 ≡ n+2 [MOD Q X] ∧ |((σ n+2:ℕ):ℝ)-n-2| ≤ H X ∧
        (n.Prime → ¬(σ n+2).Prime) :=
  IsolatedQuartic.prime_coupling hh

end
end IsolatedQuartic
end
