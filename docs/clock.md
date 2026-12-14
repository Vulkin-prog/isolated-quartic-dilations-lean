# The ternary clock and the second term at zero

This note starts from **Lemma 4.2** in [the source paper](https://doi.org/10.5281/zenodo.24578889). The two evaluations of the valuation minimum on ordered sites are proved in Lean by `equal_orders` and `unequal_orders`. The passage from averages over residues to Haar integration, the use of the Fourier formula and the asymptotics below are mathematical arguments outside Lean. The second term is proposed for review.

## A sharper statement

Fix $h\ne0$, put $v=v_3$, $s=v(h)$, $N=2|h|/3^s$ and $B=2^{1+v_2(h)}$. Define the periodic weight and its mean by

$$
 W(n)={\bf1}_{B\nmid n}\gcd(n,N)^4,\qquad
 \overline W=\frac1N\sum_{n=1}^N W(n).
$$

For $\delta=|t|\downarrow0$, put $L=\log_3(1/\delta)$. The difference of the second derivatives in Corollary 4.3 satisfies

$$
 \frac{f_h''(t)-f_h''(0)}{8\pi^2\delta}
 = \frac{10}{27}3^{2s}\big[\pi^2\overline W(L-s)+P_h(L)\big]
    +\pi^2\overline W\,\overline R_s+O_h(\delta\log(1/\delta)).
$$

The bounded correction $P_h$ is continuous, one-periodic and nonconstant. Both it and the scalar $\overline R_s$ are specified below. In natural logarithms the coefficient of $\delta\log(1/\delta)$ in the original difference is

$$
 \frac{80\pi^4}{27\log 3}\,3^{2s}\overline W.
$$

In particular $\overline W=1/2$ at $h=1$. The bounded oscillation persists after extracting the leading logarithm and dividing by $\delta$. For the unmodulated model one gets a limit after division by $\delta$.

## Removing the expectation in Lemma 4.2

Take $k\ne0,\pm h$. Write $t_0=v(k)$, $\ell=\min(s,t_0)$ and let $E$ denote the expectation $E_J 3^{4m-\sum_i v_i}$ from the lemma. A convenient description is

$$
 E=1+3^{-\ell}(E_0-1),\qquad
 E_0=
 \begin{cases}
  \frac5{13}(1-27^{-|s-t_0|}) & s\ne t_0,\\
  \frac56(3^r-1),\quad r=\max(v(k-h),v(k+h))-s & s=t_0 .
 \end{cases}
$$

To see this, translate all four sites together into the nonnegative integers and reorder them as needed. The Haar average is translation invariant. Finite ternary averages of the function on the integers converge to that Haar average since the three-adic norm is continuous, the bonus is capped and each residue of a fixed depth receives the correct mass. At an argument equal to zero the integrand is extended by zero. A cap exists because the two sites carrying unit weights are distinct. If a digit is common to all sites, two choices of the digit of the origin give all units. The third rescales all four norms by $1/3$ and the bonus by $81$. This proves the restoration factor $1+3^{-\ell}(E_0-1)$.

For the primitive configuration, the average of $3^{-v(J+x)}$ is $3/4$. The uniform error in a box of $3^d$ consecutive integers is at most $9^{-d}$. For a pair of distance of valuation $r$, let $\Phi_r$ be the mean of the product of the two norms. Let $\Psi_r$ be the corresponding mean with the additional factor $81^{\min(v(J+x),r)}$ at the first site. For different first digits at most one factor can differ from one. The product then equals the sum minus one. For equal first digits, split off that digit. This gives

$$
 \Phi_0=\Psi_0=1/2,\quad
 \Phi_{r+1}=2/3+\Phi_r/27,\quad
 \Psi_{r+1}=2/3+3\Psi_r,
$$

hence $\Phi_r=9/13-(5/26)27^{-r}$ and $\Psi_r=(5/6)3^r-1/3$.

* When $s\ne t_0$, the four primitive weights are ternary units. The sites split into two pairs of distance of valuation $|s-t_0|$, lying in different first-digit classes. The primitive minimum is zero. At most one pair can contribute a nonunit product at an origin. Hence $E_0=2\Phi_{|s-t_0|}-1$.
* When $s=t_0$, exactly one primitive sum or difference is divisible by three. The two sites meeting in that class carry unit weights. Their distance has valuation $r$. The two remaining sites are singletons in the other two classes, with weights of valuation $r$. Thus $m=\min(v(J+x),r)$ for a close site $x$. Indeed the minimum of the two close-site valuations is exactly this cap, and the other weighted valuations are at least $r$. The compensated pair and the singleton pair have disjoint nonunit loci. Hence $E_0=\Psi_r+\Phi_0-1$.

At $h=1,k=2$ this gives $E=5/3$. With the prefactor $1/27$ the unrestricted moment is $5/81$. In the class $3\mid J$ it is $\Phi_0/3=1/6$. Both ternary averages, with their prefactors, are `consecutive` in Lean.

## Extracting the singular layers

By symmetry take $h>0$. Put $q=\gcd(k-h,k+h)$ and $a=(k-h)/q$, $b=(k+h)/q$. Both $a,b$ are odd exactly when $B\nmid k-h$. Indeed their unscaled difference has two-adic valuation $v_2(2h)$, so their unscaled valuations coincide precisely below this threshold. Also $q=3^\ell\gcd(k-h,N)$. Set $\lambda=(5/18)3^{2s}$ and

$$
 R_s(j)=
 \begin{cases}
 3^{4s}(1-3^{-s})/3 & j=s,\\
 \dfrac{3^{4m}}{3}\left[1+3^{-m}
  \left(\dfrac5{13}(1-27^{-|s-j|})-1\right)\right],
     \quad m=\min(s,j)& j\ne s .
 \end{cases}
$$

Define $\overline R_s=\sum_{j\ge0}2R_s(j)/3^{j+1}$. The function $R_s$ is bounded with absolutely summable first differences. Substituting the two evaluations of $E$ gives the exact identity

$$
 (k^2-h^2)^2\rho_h(k)=W(k-h)
 \left[
 R_s(v(k))+\lambda\sum_{\pm}(3^{v(k\pm h)}-3^s)_+
 \right].
$$

For $v(k)\ne s$ both positive parts vanish. For $v(k)=s$ just one survives. Write the right hand side as $b_k$. Since $b_k=O_h(1+k)$, one has $k^4\rho_h(k)=b_k+O_h(1/k)$ for $k>2h$.

Write $g(x)=(1-\cos(2\pi x))/x^2$ with its continuous value at zero. It has $|g(x)|+|g'(x)|\ll(1+x^2)^{-1}$ and $\int_0^\infty g(x)\,dx=\pi^2$ by integration by parts and the Dirichlet integral. The formula for the second-derivative difference in the paper becomes

$$
 \frac{f_h''(t)-f_h''(0)}{8\pi^2}
 =\delta^2\sum_{k\ge1,\ k\ne h} b_k g(k\delta)
     +O_h(\delta^2\log(1/\delta)).
$$

Here the finitely many small indices cost $O_h(\delta^2)$ and the error on $k>2h$ follows by splitting at $1/\delta$.

The $R_s$ part contributes $\delta\pi^2\overline W\,\overline R_s+O_h(\delta^2)$. In detail, expand $R_s(v(k))$ as its value at zero plus its successive differences times $\mathbf1_{3^j\mid k}$. Each layer has the claimed product of means by the Chinese remainder theorem. The sum of $g(k\delta)$ over any one positive residue progression of step $D$ is $\pi^2/(D\delta)+O(1)$ uniformly, by comparison with the integral on each mesh cell using total variation. There are at most $N$ progressions per layer, and the coefficients are absolutely summable.

## The periodic term

Expand each positive part as $\sum_{r>s}2\cdot3^{r-1}\mathbf1_{3^r\mid k\pm h}$. On either progression $k=\pm h+3^r n$ the weight is exactly $W(n)$, because $N\mid2h$ and $3$ is a unit modulo $N$. Put

$$
 F(a)=a\sum_{n\ge1} W(n)g(an),\qquad C=\pi^2\overline W.
$$

Up to an error $O_h(\delta^2\log(1/\delta))$, the two singular parts together contribute

$$
 \frac{4\lambda}3\delta\sum_{r>s} F(3^r\delta).
$$

For the finitely many $r$ with $3^r\le 2h$, accepting $n\ge1$ throughout changes only $O_h(1)$ terms per progression and translating the mesh by $h\delta$ changes its sum by $O_h(1)$ by bounded variation. For $3^r>2h$ the index $n=0$ is either excluded or has zero weight. The sum of errors in replacing $g((3^r n\pm h)\delta)$ by $g(3^r n\delta)$ is bounded by

$$
 O_h\left(\delta\sum_{n\ge1}\frac1{1+(3^r n\delta)^2}\right)
 =O_h\left(\min(3^{-r},3^{-2r}/\delta)\right).
$$

Multiply by $\delta^2 3^r$ and sum on either side of $r=L$ to get the claimed error.

There is an exact plateau at the small end. Indeed $W(n)$ depends only on $\gcd(n,N)$ and can be written $\sum_{d\mid N} c_d\mathbf1_{d\mid n}$ by finite divisor inversion. Then $\sum c_d=W(N)=0$ and $\sum c_d/d=\overline W$. The Fourier series of the second Bernoulli polynomial gives

$$
 F(a)=\frac{\pi^2}{a}\sum_{d\mid N}\frac{c_d}{d^2}\{da\}(1-\{da\}).
$$

Here braces mean fractional part. Hence $F(a)=C$ for $0<a\le 1/N$, $F(a)=O_h(1/a)$ as $a\to\infty$ and $F$ is continuous. Define

$$
 P_h(u)=\sum_{j\in\mathbb Z}
 \left[F(3^{j-u})-C\mathbf1_{j\le0}\right]-Cu.
$$

The tails converge locally uniformly. Shifting the index by one proves periodicity. With $u=L-\lfloor L\rfloor$ the omitted negative tail is exactly zero for large $L$, so $\sum_{r>s}F(3^r\delta)=C(L-s)+P_h(L)$. This proves the expansion.

To see that the periodic term cannot be absorbed into a constant, increase $u$ from zero to a small positive value and put $\epsilon=1-3^{-u}$. For $j\ge0$, $F(3^j)=0$ and $F(3^{j-u})\ge0$. For every such $j$ with $3^j\epsilon\le1/N$, symmetry of the Bernoulli expression around an integer gives $F(3^{j-u})=C\epsilon/(1-\epsilon)$. There are $\log_3(1/\epsilon)+O_h(1)$ such indices. The finitely many varying terms with $j<0$ and the linear correction cost only $O_h(u)$, by the piecewise smooth formula. Since $C>0$, the right difference quotient of $P_h$ at zero is unbounded.

For $h=1$ the formula reduces to $F(a)=\pi^2\operatorname{dist}(a,\mathbb Z)/(2a)$. Thus $P_1(0)=-C$ and $P_1(\log_3 2)=C(1/2-\log_3 2)$. These give two explicit limits for a numerical check.

## Baseline

With no ternary modulation the periodic weight is $W_0(k)=\mathbf1_{B\nmid k-h}\gcd(k-h,2h)^4/3$. The expansion $k^4\rho_h^{(0)}(k)=W_0(k)+O_h(1/k^2)$ and the same bounded-variation estimate yield

$$
 (f_h^{(0)})''(t)-(f_h^{(0)})''(0)=8\pi^4\overline W_0\,\delta+O_h(\delta^2),
$$

where the mean is taken modulo $2h$.

## Checks and boundaries

`scripts/audit.py` integrates the original weighted minimum by an independent tree of ternary residue classes. It stops on a singleton only when the minimum is forced by the other sites. `scripts/cusp.py` tests the second term against discrete Fourier sums at two phases. Both are diagnostics. The expansion uses the paper's Fourier identity as a premise and has not been through an independent peer review.
