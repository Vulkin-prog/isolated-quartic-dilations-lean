# An isolated quartic correlation under signed prime dilations

Lean 4 companion to Brice Pouly’s [article](https://doi.org/10.5281/zenodo.24578889). **Partial formalization.** The [statement map and research log](docs/findings.md) distinguish proved results from analytic and probabilistic steps still open. One candidate Palomar comparison is prepared for this article. No registry submission or revised manuscript is claimed.

* [Denser support](docs/packing.md) with pairwise disjoint free labels, exact signed interpolation, density $5/96$ before further sieving and reflected class densities even for infinite prime sets.
* [Three-adic averages](docs/clock.md) in closed form. The note derives a proposed leading constant and a periodic second term for the spectral cusp.
* [Finite-group box comparison](IsolatedQuartic/Boxes.lean) for different laws in each direction and [reciprocal error propagation](IsolatedQuartic/Strata.lean) to every later stratum.
* [Involutive coupling](docs/windows.md) excluding simultaneous primes anywhere in two growing windows.

## Reproduce the checks

Use [Lean 4.37.0-rc2](lean-toolchain) and the committed dependency manifest.

```sh
lake exe cache get
lake build
python3 scripts/axioms.py --check
lake comparator --paranoid --json
python3 scripts/check_sources.py
python3 scripts/audit.py
python3 scripts/cusp.py
```

The last command needs NumPy. The source verifier accepts a local directory containing the [pinned Zenodo files](docs/source.json). The [concordance](docs/concordance.md) locates every numbered source statement.

[Challenge](Challenge.lean) is independent of the proof library and deliberately leaves exactly 68 statements open. [Solution](Solution.lean) supplies the corresponding checked theorems. All six local kernel reports passed the [comparison](docs/comparator-report.json). The [inventory](docs/axioms.json) checks 333 declarations against the permitted axioms. See the [validation hashes](docs/validation.json), [rendering check](docs/rendering.json) and [metadata](formalization.yaml).

Software is licensed under [Apache-2.0](LICENSE). The source paper and headings retain [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [NOTICE](NOTICE) and [code provenance](docs/reuse.json). OpenAI Codex (GPT-6) developed and checked this project at the author's request.
