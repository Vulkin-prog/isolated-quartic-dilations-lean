# Research log and coverage

The [concordance](concordance.md) and [edition manifest](source.json) identify the fifteen numbered statements of [Zenodo 24578889](https://doi.org/10.5281/zenodo.24578889). This is a partial formalization with extensions. No replacement manuscript has been issued.

## Changes supported by proofs

1. The [sixteen progressions](packing.md) have a strictly larger density for every permitted prime set. The only exceptional local ratio is at 11. The arithmetic, the infinite and masked limits, and deterministic interpolation of sign targets are kernel checked. The application to uniform phase estimates still uses the paper's probabilistic argument.
2. The [ternary calculation](clock.md) evaluates the clock in two closed forms by reducing the minimum to one capped valuation. The proposed second term in the spectral cusp is a nonconstant periodic function of the logarithm. Its derivation after the clock computation is outside Lean.
3. The local box bound holds for a different distribution in each coordinate. The proof uses a variance identity for a single face and commutation of adjacent faces. It removes the mixed Gowers–Cauchy–Schwarz and Hölder steps of the proof of Lemma 5.2.
4. Any error against Liouville gives divergent reciprocal mass in **every** later prime-factor stratum. Finiteness on a cofinal set of strata suffices for equality. In the formal argument $g$ can be integer valued.
5. The [involutive coupling](windows.md) simultaneously separates all prime offsets in two slowly growing windows, with no incomplete-period loss.

These are proposed improvements. No contradiction to a numbered assertion was found in the covered arguments.

## Statement map and remaining obstacles

| Source | Result in this project | What is still needed |
|---|---|---|
| Theorem 1.1 | `program`, `natural_density`, `positive_density`, `masked_density`, `reflected_density`, `gain_finite` and `previous_limit`. The four-label distribution and deterministic signed lift are exact. | Construct independent block inputs on the infinite index set. Prove simultaneous polynomial discrepancy, the weighted conclusions and density of failure outside $S$. The constant target sign version of interpolation alone says nothing about cancellation elsewhere. |
| Proposition 2.1 | `agree_twice`, `isolates`, `repeated` and `outside` handle the intersection, displacement and free-label tests. `influence_identity` and `influence` give the squared-load calculation. | Count all exceptional line matches and pass from pointwise expectations to one realization with the prescribed affine centres. |
| Proposition 3.1 | The deterministic truncation and concentration inputs above are reusable. | The uniform meshes for multiplicative weights and four separate rough-cofactor observations, and the summable probability estimate. |
| Proposition 3.2 | Free parts for an outside dilation are distinct. The finite sieve and exact signed lift are available. | Moving prime sampling of the three products, and the simultaneous short-interval concentration bound. |
| Theorem 4.1 | `consecutive` gives $1/6$ and $5/81$ for the arithmetic averages including the prefactor. | The compact dual, conditional Haar laws, triple independence, spectral identification and regularity. |
| Lemma 4.2 | `frequencies` describes the quadratic annihilator. `one_site`, `equal_orders` and `unequal_orders` evaluate the full ternary minimum after ordering the sites and removing common digits. | The primitive integer lattice, Haar inversion and Fejér passage producing the Fourier formula. The classification of $h,k$ into the two digit geometries is written out in the note. |
| Corollary 4.3 | `main_term`, `layers` and `leading_digit` give the local identities. The [note](clock.md) goes beyond comparability. | Formal summation over progressions, real differentiation, Bernoulli series and asymptotic error estimates. |
| Theorem 5.1 | `signed_lift` gives exact identities on a prescribed set. | The multiscale realization must also preserve conditional word laws, the prime-power values and the specified uniform range of local Gowers tests. The summable sieve for Theorem 1.1 cannot provide that construction. |
| Lemma 5.2 | **Proved**, including different laws, by `mixed_boxes` and `local_boxes`. | The statement is at the level of raw averages. The recursive convention is explained below. |
| Lemma 5.3 | Open. | Count changed vertices in the normalized interval cube and pass to averaged norms uniformly in the length. |
| Proposition 5.4 | Open. | Couple the fixed-word tests to local orders and prove the two phase lower bounds with the manuscript's cyclic normalization. |
| Proposition 6.1 | Open. | The explicit band construction, the weighted prime averaging and the lower bound for the moving dilation defect. |
| Corollary 6.2 | **Proved** in stronger form by `next_stratum`, `every_later` and `cofinal`. | Applying it to the two realizations still depends on Proposition 6.1 to supply a disagreement. |
| Proposition 7.1 | Open. | The stationary Markov matching, integrations on the torus, maximal Fourier estimates and diffuse rectangle limit. |
| Proposition 8.1 | **Proved** by `prime_coupling` and strengthened by `window_coupling`. | The finite permutation formulation implements the exact uniform marginals by an involution and the two stated image equalities. |

The large outstanding steps combine infinite products of probability laws, simultaneous almost-sure bounds, compact harmonic analysis and the particular multiscale integer construction. The new proofs isolate the finite-group inequality, the entire coupling, and the digit and sieve computations so that these lines can be checked independently of those longer developments.

## Convention for the box proof

`boxes [μ₁,…,μₛ] f` takes a uniform translate $t$ in a finite abelian group. Each call of `step` independently chooses $u,v$ with its coordinate law and replaces the function by $f(\,\cdot+u)\overline{f(\,\cdot+v)}$. The final functional takes the real part of the mean. Expanding one direction at a time gives precisely the conjugation parity in the box average. The average is real for positive order since its last direction is a sum of squares. With uniform laws, turning each pair into its first point and the difference gives the ordinary normalized cube average. Thus no $2^s$-th root is taken. `variance` identifies the one-direction difference as a spatial variance separately on each real coordinate, and `commute_steps` moves any direction to that position. The result holds also for the empty list as equality.

## Reproducibility

The [exact checks](samples.json) examine 2,016 pairs of label progressions, 6,000 individual labels, five finite sieves and 13,803 nondegenerate spectral pairs including valuation 30. The independent computation splits ternary cylinders until the remaining minimum is known. The [frequency check](cusp.json) sums 21,523,360 even frequencies for each of eight scales. Its reported upper tail bounds do not include floating-point rounding. These scripts are outside the kernel. Periodic counting and CRT code are adapted from [the small-roots project](reuse.json), with first powers and a different base period here.
