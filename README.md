# Continuous ergodic decompositions and a single test measure

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25554453.svg)](https://doi.org/10.5281/zenodo.25554453)

**Yuanhongde Wang** · Independent preprint · 15 December 2026

[Paper](paper/main.pdf) · [Source question](TARGET.md) · [Adversarial review](REVIEW.md) · [Lean proofs](lean/Decomposition.lean) · [Exact checks](verification/README.md)

This project answers [Kra, Moreira, Richter and Robertson, JAMS 37 (2024), Question 8.5](https://par.nsf.gov/servlets/purl/10501685#page=43). A continuous ergodic decomposition assigns a probability to each point continuously, giving the point's ergodic component almost everywhere. Exceptional points are allowed.

## Main results

For a homeomorphism of a nonempty compact metric space, **one invariant probability tests all invariant probabilities**. Choose any dense sequence in the space of ergodic probabilities with its weak topology. Mix the chosen probabilities with weights 1/2, 1/4, 1/8 and so on. The following conditions are equivalent.

1. Every invariant probability admits a continuous ergodic decomposition.
2. This single mixture admits one.
3. Whenever points in the supports of two sequences of ergodic probabilities approach one another, the probabilities approach one another weakly.
4. Averages of every continuous function converge uniformly on the measure centre, the closure of the union of the ergodic supports.

The same measure witnesses the worst essential uniform approximation error for every continuous observable and every continuous candidate. Theorem 3.1 gives the exact optimum for a prescribed Lipschitz constant. In Example 3.2 every finite mixture passes and a countable one has optimal continuous error **1/4** for the coordinate function.

### The homogeneous case

| System and probability | Conclusion |
| --- | --- |
| Affine diffeomorphism on a compact Lie homogeneous space with invariant volume | Always continuous, with Lipschitz control on each component |
| Nonzero horocycle time map on a single compact hyperbolic surface's unit tangent bundle | Unique invariant probability |
| Diagonal horocycle time map on the square, with half product volume and half diagonal volume | No continuous ergodic decomposition |

These statements separate the Haar convention in the authors' nilsystem lemma from the choice of arbitrary invariant probabilities in the question's discussion.

## Reproduction

```sh
python3 verification/check.py | diff -u verify.log -
./lean/verify.sh
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

Use Python 3.9 or later, Lean 4.33.1 with the pinned Mathlib revision, and pdfLaTeX. The [Lean guide](lean/README.md) gives dependency setup and the formalization boundary. The [build transcript](lean/build.log) includes axiom reports. The [finite transcript](verify.log) covers exhaustive small permutation systems, conflicting labels, binary words and a matrix identity.

The mathematical proof is in the paper. Lean checks the conditional-expectation criterion, the sharp Lipschitz feasibility theorem, a support obstruction and the countable selection and mixture arguments. The applications of ergodic theorems and the homogeneous-space proofs remain on paper. The independent exact checks are finite.

## Citation and provenance

See [CITATION.cff](CITATION.cff) for the suggested citation and [LICENSE](LICENSE) for the license. This is an AI-assisted research preprint and has not undergone independent peer review. The search for previous answers is described in [TARGET.md](TARGET.md).
