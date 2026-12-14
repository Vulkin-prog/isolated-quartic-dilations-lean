# Source concordance

Brice Pouly, [An isolated quartic correlation under signed prime dilations](https://doi.org/10.5281/zenodo.24578889). The statement headings and source locations refer to the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) Zenodo release. This index pairs the printed headings with TeX environments in input order. It includes 15 entries. Labels, when shown, are taken from the statement. A heading may introduce an external input, a conditional statement or a result proved in the paper. The index records their locations without assigning proof status.

Page numbers count PDF pages starting at one. File paths are relative to the root of the source ZIP. [The machine-readable index](statements.json) includes full paths and SHA-256 digests of the inclusive line spans, with LF line endings and no final newline. The `refs` field lists explicit LaTeX cross-references in the statement only. It does not describe the proof dependencies.

## `Isolated_Quartic_Correlation.pdf`


### `main.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 1.1 | 1 | 48–61 | `An isolated quartic mean` |

### `blocks.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 2.1 | 3 | 34–40 | `Affine copies of the four sites` |
| Proposition 3.1 | 5 | 83–90 | `coarse` |
| Proposition 3.2 | 6 | 101–109 | `spectators` |

### `division.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 4.1 | 7 | 34–40 | `adic` |
| Lemma 4.2 | 8 | 66–73 | `spectrum` |
| Corollary 4.3 | 9 | 97–103 | `Behaviour at zero frequency` |

### `realisation.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 5.1 | 10 | 8–20 | `real` |
| Lemma 5.2 | 12 | 81–95 | `Local boxes control a global norm` |
| Lemma 5.3 | 14 | 151–159 | `density-stability` |

### `local-orders.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 5.4 | 16 | 8–19 | `The first order requiring a cutoff` |

### `bands.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 6.1 | 17 | 7–14 | `moving` |
| Corollary 6.2 | 19 | 60–66 | `strata` |

### `comparisons.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 7.1 | 20 | 6–17 | `matching` |
| Proposition 8.1 | 22 | 63–70 | `coupling` |

## Reproduce the source check

Run `python3 scripts/check_sources.py` from the project root, or supply a directory containing the original ZIP and PDF files as its argument. It checks every artifact against [the pinned release](source.json), reads the TeX in memory and verifies the span digests. This is a source-integrity check. Correct interpretation of every statement still requires reading the paper.
