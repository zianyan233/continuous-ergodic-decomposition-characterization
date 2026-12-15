# Adversarial review

This is a self-review of the proof in [the paper](paper/main.pdf). It records the objections tested and the hypotheses used to answer them. It does not represent independent peer review.

## Target and scope

**Could one isolated positive example be too weak for Question 8.5?**
Theorem 1.1 gives an equivalence for every compact metrizable invertible system with a freely chosen invariant probability. Lemma 2.1 tests a specified probability. Theorem 4.1 addresses the homogeneous class under the invariant-volume convention used for nilsystems. The last section distinguishes ordinary compact surface horocycles from diagonal homogeneous examples.

**Does a known theorem already settle the claim?**
Uniform convergence and continuous pointwise ergodicity have an established literature, including Downarowicz–Weiss and Xu–Zheng. The paper uses no claim of priority for that equivalence. The quantifier over measure-specific decompositions, its reduction to a single countable mixture, the simultaneous error formula and the discrete affine proof are the contributions proposed here. Starkov's work concerns the structure of decompositions of homogeneous flows. Moore's theorem is an input. Furstenberg's classical single-surface theorem is explicitly credited. Searches by question number, authors, exact phrase, homogeneous flows, conditional expectations and affine systems located no direct resolution of the selected question. Search coverage and novelty remain subject to external review.

## Probability and topology

**Could the component map be modified on exceptional points to evade a collision?**
No. The joint law and its support are unchanged by modifying a version on a null set. A continuous graph containing the law almost surely contains its entire support. Conversely, compactness makes a single-valued closed relation continuous on its projection. For the extension outside the support, the proof uses Tietze on scalar observables and the source's Lemma 6.2. Extending arbitrary coordinates separately does not by itself produce probabilities.

**Why is a typical point in its own component support?**
Genericity alone would be insufficient. For each open basis set, the event of zero conditional mass is invariant modulo null sets, and its intersection with that open set has measure zero. Second countability lets one remove one null set for all basis sets.

**Do the selected measures only test countably many observables?**
One can select pairs dense in the incidence relation before choosing any observable or error tolerance. Even a dense sequence of ergodic labels alone works by lower semicontinuity of mass on open sets, as shown in the paper. Absolute continuity transfers genericity from the mixture to each summand. Full support on each summand's support and closure give the identity of joint supports, hence every continuous test simultaneously. No uncountable intersection of conull sets is needed.

**What if labels converge to nonergodic measures?**
The closure lives in all probabilities. No closedness of the extreme boundary is used. In the uniform-convergence argument the only integrals initially identified are over ergodic probabilities. Their barycentres then give all invariant probabilities. The contradiction uses a limit of empirical measures, which need only be invariant.

**Can one test on finite mixtures alone, or demand uniformity on the whole space?**
Example 3.2 rules out the finite-mixture test. For the second issue take the two constant binary sequences together with all translates of one step sequence. Only the two fixed points carry invariant probabilities. Every decomposition is continuous on the support and extends, but averages of the coordinate function cannot converge uniformly on the entire space, since translates allow an arbitrarily long initial zero block followed by ones.

**Is there a sign or factor error in the minimax formula?**
The triangle inequality uses two errors of size r. At a constrained point, its own upper cone gives the upper bound and every cone gives the lower bound. At slope zero this reduces to half the full range. At a repeated base point even infinite slope cannot remove half the vertical spread. The independent finite checker uses negative cycles for the lower bound. The proof gives a minimum for fixed slope and states an infimum for arbitrary continuous candidates.

## Homogeneous systems

**Is a logarithm of a real automorphism always available?**
A single power can fail, even for a negative scalar on a line. Kill the torsion of the group of eigenvalues first. The conjugate sum of logarithms exponentiates to the square, which explains the second factor of two. The nilpotent logarithm preserves the derivation identity by polynomial continuation. Integration takes place on the simply connected cover, so no logarithm has to preserve a lattice at intermediate times.

**Does a discrete invariant vector have to be fixed by the original flow?**
No. In Lemma 4.3 the vector defines a constant section in a new unitary representation with the twisted boundary rule. The implementing identity is needed both for that rule and for conjugation. The function obtained by acting on this particular section is continuous in the time variable. Thus the almost-everywhere identity for each fixed group element can be evaluated at time zero by continuity. The argument never restricts a general measurable section to a null slice.

**Does an adjoint bound on a quotient control the original action?**
Only after projecting to the normal subgroup invariants. Normality gives covariance of this projection. Truncation, Haar smoothing and full support give the uniform translation estimate for its continuous version. The lifted logarithms may differ from the original ones by large vectors in the ideal. Equality of exponentials in the quotient suffices since the projected function is invariant at every point. The argument uses a local section of an orbit map and does not require the quotient action itself to be transitive on the original space.

**What about disconnected groups or a missing invariant volume?**
The identity component has open orbits, exactly the finitely many connected components of the compact quotient. Smooth estimates are made within components. Existence of an invariant probability is explicit. Compactness of a homogeneous space alone would not imply that assumption.

**Could diagonal horocycles contradict unique ergodicity on closed surfaces?**
The product space has two simple ambient factors. The adjoint action is unbounded in each, so Moore's normal subgroup is the whole product. Product volume is ergodic, but the proper invariant diagonal carries another ergodic probability. Their mixture gives the obstruction. On a single compact surface, averaging a time-map-invariant probability over one period gives flow-invariant volume. Ergodicity of volume for the time map makes the barycentre extreme and forces uniqueness.

## Verification boundary

The formal proofs apply to conditional expectations in Mathlib and to the geometric and mixture arguments identified in [the Lean guide](lean/README.md). The Lie-theoretic and pointwise ergodic inputs are mathematical proofs or cited results in the paper. The exact programs exercise finite cases only. The status is a mathematical claim with these verification boundaries.
