# One involution for two growing windows

Proposition 8.1 of [the article](https://doi.org/10.5281/zenodo.24578889) separates primes at two individual positions. The result `window_coupling` in [Coupling.lean](../IsolatedQuartic/Coupling.lean) gives more. For any positive displacement budget tending to infinity there is an integer function $J(X)\to\infty$ and a permutation $\sigma$ of $(X,2X]\cap\mathbb N$, equal to its own inverse, with

$$
 |\sigma(n)-n|\le H(X),\qquad \sigma(n)\equiv n\bmod J(X)!.
$$

For every $n$ in the interval, at least one of the two integer windows $[n,n+J(X)]$ and $[\sigma(n),\sigma(n)+J(X)]$ is free of primes. The windows are allowed to extend past the right endpoint. This is needed even for the translated uniform law in the paper.

## Finite construction

Fix $J$ and a positive modulus $q$. Choose a positive $M$ coprime to $q$ with $3(J+1)\varphi(M)\le M$. Such $M$ exists by divergence of reciprocal prime mass beyond $q$. In Lean, `mass_totient` proves the elementary inequality

$$
 \varphi(M)\left(1+\sum_{p\mid M}1/p\right)\le M
$$

for a squarefree product of primes. Set $D=qM$. It suffices that $X\ge2D$ and $H(X)\ge D$.

A residue $r$ modulo $M$ is a candidate if some $r+i$, $0\le i\le J$, is coprime to $M$. Any window containing a prime starts in a candidate residue since $n>X\ge M$. There are at most $(J+1)\varphi(M)$ candidate residues. Assign two private noncandidate residues to each, tagged forward and backward.

* If $n+D\le2X$, take the unique point of $[n,n+D)$ in the forward target class modulo $M$ and in $n$ modulo $q$.
* Otherwise take the unique such point in $(n-D,n]$ using the backward target.

Both intervals are contained in the original dyadic interval when used. If targets coincide, their tags and starting classes coincide. The sources are therefore congruent modulo $D$ and on the same side of the common target at distance less than $D$. They are equal. The directed pairs are disjoint because each target is a noncandidate. Swap every pair and fix everything else. This proves `finite_coupling`, including arbitrary incomplete periods at either endpoint.

For $q=J!$, each fixed $J$ eventually works. Taking the largest successful $J\le X$ makes $J(X)$ tend to infinity without imposing any monotonicity on $H$. Now $U$ uniform on the interval and $V=\sigma(U)+2$ have the exact required marginals. The offsets $(0,2)$ are covered eventually. In `prime_coupling` the two image equalities and involutivity encode this assertion directly.

The same argument can separate other finite lists of nonnegative offsets by using their maximum as $J$. This coupling concerns the two marginal intervals. It gives no assertion about the number of twin primes at a fixed exact displacement.
