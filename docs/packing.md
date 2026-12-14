# Replacing the two classes modulo 264

For the construction in [Sections 1–3](https://doi.org/10.5281/zenodo.24578889), start with the following sixteen progressions $m=r+Tk$ for $k\ge0$. The columns are in the order $m,m+1,3m+1,3m+2$.

| $T$ | Residues $r$ |
|---:|---|
| 192 | 70, 73, 118, 121 |
| 288 | 28, 124, 163, 259 |
| 384 | 25, 190, 193, 358 |
| 576 | 22, 214, 361, 553 |

Each progression has its reflection $T-1-r$ in the same row of this table. Exclude every $m$ for which some $p\in S$, $p\ge5$, divides the product of the four arguments. This includes $11$ if it belongs to $S$.

## Certificate

For each of the 64 columns, strip the powers of two at its initial argument to get a denominator $d$. It is always $1,2$ or $4$. The whole free column, before additional sieving, is

$$
 u(k)=u_0+c k,\qquad
 u_0=L_i(r)/d,\qquad c=T L_i'/d.
$$

The slope is a positive multiple of six, $\gcd(u_0,6)=1$, and the product of the four denominators at each row is eight. For every two different columns $(u_0,c),(v_0,e)$ the integer $u_0-v_0$ is nonzero modulo $\gcd(c,e)$. Hence the 64 infinite images are disjoint. Within a column equality forces equality of the index. Further sieving only deletes rows. This is the complete finite test. See `rows_valid`, `rows_disjoint`, `unique_label` and `disjoint_free`. An integer packing search suggested the classes. The certificate uses no optimizer and makes no optimality claim.

Each retained block has total stripped sign $-1$. Given independent fair $a,b,c$ and an independent sign $B_m$ of expectation $b(m)$, put $-B_mabc$ on the last free argument. Equivalently a label pattern $\epsilon$ has probability $(1-b(m)\prod_i\epsilon_i)/16$. Its proper marginals are uniform. The Lean theorem `program` works pathwise, with any prescribed row signs and singleton choices. The probability calculation is `proper` and `block_moment`. Multiplication by the sign at 1 preserves all even products and the magnitude of the odd sums.

## Density

Exactly 60 of 1152 classes occur. The gain is

$$
 \frac{\tfrac5{96}\prod_{p\in S,\ p\ge5}(1-4/p)}
      {\tfrac1{132}\prod_{p\in S,\ p\ge5,\ p\ne11}(1-4/p)}
 =\begin{cases}55/8&11\notin S,\\35/8&11\in S.\end{cases}
$$

The four roots at a prime $p\ge5$ are distinct. The finite CRT calculation applies at the new initial modulus since its only prime factors are 2 and 3. Through any cutoff $z$, the difference between finite and full counts divided by $X$ is at most $12\sum_{p\in S,\ p\ge5,\ p>z}1/p$ for $X\ge1$. Intersecting both tests with a fixed mask cannot increase the lost count. Reflection on a common period gives identical masked counts for $r$ and $-1-r\bmod q$, even if $q$ shares factors with the period. Taking limits gives `masked_density` and `reflected_density`. The infinite product is positive under reciprocal summability. For $S=\{2,3\}$ the constant row means 1 and $1/3$ give candidate means $5/96$ and $5/288$.

## How to transfer the construction

The following continuation uses the probability argument in the article. Its full formalization is open.

* In Proposition 2.1 the line attached to a matched site is unchanged except for its denominator from the new table. The choice of progression has sixteen possibilities. A pair of different affine lines still meets at most once. Coincident lines give the same ordered map and the same test for an $S$-unit ratio. Thus the exceptional-row cost remains $O(D(CX)^2)$ with a different absolute constant. If supported parts are truncated, take the cutoff at least 4 so that no target row is lost at the identity map.
* For every $Q_h$ the root test and the four repeated-root reductions are unchanged. Outside $S$, the two free parts of $n,pn$ are strictly ordered. Each random input still changes at most four labels. For a finite set $E$ of retained supported parts the exact sum of squared label loads is $\sum_{d,e\in E}\lfloor X/\max(d,e)\rfloor$. The old upper bound $X(\sum_{d\in E}d^{-1/2})^2$ follows directly. Both are proved in `Influence.lean`.
* The same bounded-differences, truncation and mesh estimates now apply. The test families and their cardinalities are independent of the mask. For finite $S$ one can take $1152\prod_{p\in S,\ p\ge5}p$ in Proposition 3.2. The moving primes eventually avoid this fixed modulus.

This replaces the support in the theorem. It does not assert that the original two classes are contained in the new set. A statement requiring the original support can retain its original certificate.
