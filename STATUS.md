STATUS: SOLVED

**Target** · [Question 8.5](TARGET.md) in Kra, Moreira, Richter and Robertson, *Infinite sumsets in sets with positive density*, JAMS 37 (2024), §8.2.

**Answer** · Theorem 1.1 of the [paper](paper/main.pdf) characterizes systems admitting continuous ergodic decompositions for all invariant probabilities. One countable mixture suffices. The property is equivalent to uniform convergence of continuous ergodic averages on the measure centre. Lemma 2.1 tests an individual probability. Theorem 3.1 computes the sharp approximation error. Theorem 4.1 covers affine diffeomorphisms on compact homogeneous spaces with invariant volume. Proposition 5.1 distinguishes the single-surface and diagonal horocycle examples.

**Evidence** · The complete mathematical proof is in the paper. The [adversarial review](REVIEW.md) is a self-review. Lean 4.33.1 and Mathlib checked 11 declarations with no unfinished proofs, errors or warnings. Only the standard axioms appear in [the transcript](lean/build.log). The [formal scope](lean/README.md) includes the conditional-expectation test, the two-error bound, support collisions and the countable-mixture argument. The applications of the ergodic theorems and the homogeneous-space analysis remain paper proofs. The [exact checks](verify.log) are finite.

This is an independent preprint. The literature search found no direct answer to the target and cannot guarantee priority. There has been no independent peer review.
