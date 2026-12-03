[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24280415.svg)](https://doi.org/10.5281/zenodo.24280415)

English | [Français](README.fr.md)

# Tests of proximity to a periodic grid

**Methodological working paper — version dated November 16, 2026.**
Study of conditional calibration applied to five meson masses. The
document is presented for discussion and revision, with no claim
of peer review.

Its contribution is the exact calculation of the effect of the phase of the extrema on the
fitted reference M1, together with the minima of the three references over the
selected bands and a reproducibility package. The principles of
conditioning, the Irwin–Hall distribution, and randomization are classical.
Section 1.1 of each article presents prior work, the comparison
with these results, and the scope of the targeted literature search.

The dataset is a purposively selected, retrospective case study: three precisely measured masses
and two resonances with wider bands make it possible to distinguish
variations in the score and the upper extremum. The excluded states and the
limitations of this selection are detailed in both manuscripts.
Axiophysis is an interactive physics research and simulation laboratory
that enables the exploration of models based on explicit laws, metrics, and
initial conditions. Its Phylab module structures an iterative research
process around hypotheses, numerical experiments,
results, and reports. Phylab was used to explore this
case study; the accompanying calculations and proofs are reproduced using Python and Lean.

| Item | File |
|---|---|
| French manuscript | [fr/article.tex](fr/article.tex) |
| French PDF | [fr/article.pdf](fr/article.pdf) |
| English manuscript | [en/article.tex](en/article.tex) |
| English PDF | [en/article.pdf](en/article.pdf) |
| Standalone Lean proof | [lean/Preuve.lean](lean/Preuve.lean) |
| Lean instructions and scope of the formalization | [lean/README.md](lean/README.md) |
| Masses and rational computation | [reproductibilite/Masses.csv](reproductibilite/Masses.csv) · [reproductibilite/Calculs.py](reproductibilite/Calculs.py) |
| Audit checks and saved output | [reproductibilite/Verifier.py](reproductibilite/Verifier.py) · [reproductibilite/verification.txt](reproductibilite/verification.txt) |

## Compile both manuscripts

With TeX Live or an equivalent LaTeX distribution, run two compilation passes in each subdirectory to resolve references.

```bash
(cd fr && pdflatex -halt-on-error article.tex && pdflatex -halt-on-error article.tex)
(cd en && pdflatex -halt-on-error article.tex && pdflatex -halt-on-error article.tex)
python3 reproductibilite/Calculs.py
python3 reproductibilite/Verifier.py
```

An alternative that does not require a full TeX Live installation is Tectonic (version
used for the supplied PDFs: 0.17.0). It downloads TeX resources on
the first run and resolves references automatically:

```bash
tectonic fr/article.tex
tectonic en/article.tex
```

The supplied PDFs use A4 paper. The additional checks
use only the Python standard library, a fixed seed, and
200,000 draws per configuration. They compare exact outputs, directly count
the preimages of the density, explore 334 configurations, and
cross-check probabilities using Monte Carlo. These sampled checks do
not replace proofs of global minima. Instructions for rerunning Lean are provided in
[lean/README.md](lean/README.md).

Both texts share the same values and statements. The author is Frederic
Loth, an independent researcher. The sources, PDFs, data, and proofs make up the
package accompanying this working paper.

The French and English sources contain the same scientific results. The Lean file and the rational Python program are shared by both versions.

## Repository and archiving

This directory is the root of the standalone repository
`Lotheon-papers/2026.11.periodic-meson-grid`. The name combines the year and month
with the English translation of the subject: “periodic meson grid”.

Published versions are identified by GitHub releases. Once
Zenodo integration is enabled for this repository, each newly published
release is archived and assigned a DOI. The archive includes both language versions,
the data, the calculations, and the proofs for this publication.
[GitHub–Zenodo documentation](https://docs.github.com/en/repositories/archiving-a-github-repository/referencing-and-citing-content).
