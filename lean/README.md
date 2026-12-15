# Lean verification

Lean 4.33.1 and Mathlib v4.33.1 are pinned in the toolchain and manifest. From the repository root, install the cache for the imported modules and run the audit.

```sh
./lean/locked.sh lake exe cache get Mathlib.MeasureTheory.Measure.Support Mathlib.MeasureTheory.MeasurableSpace.Invariants Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic Mathlib.Topology.TietzeExtension Mathlib.Tactic.Linarith
./lean/verify.sh
```

The wrapper takes an exclusive lock on `/tmp/math-sprint-lean-build.lock`. The check compiles the proof file in Lake's environment, treats warnings as errors, inspects the printed axioms and writes `build.log` on success. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## What is proved

| Declaration in `Decomposition` | Mathematical content |
| --- | --- |
| `compact_selection` | A compact scalar relation extends to the graph of a continuous function exactly when its vertical sections are single-valued. |
| `closed_test`, `version_iff` | Almost-sure closed constraints are equivalent to containment of joint support. For bounded measurable data, single-valuedness is equivalent to a continuous version. |
| `projection_iff` | For Mathlib's conditional expectation onto `MeasurableSpace.invariants T`, the real-observable property of KMRR Lemma 6.2 is equivalent to single-valuedness of every scalar joint support. |
| `envelope_iff`, `sharp_error` | For every nonnegative slope and real tolerance, an approximant exists exactly when every ordered pair satisfies the two-error bound. This is the sharp bound in feasible-threshold form. |
| `collision` | Two dominated component measures with intersecting supports and different almost-sure scalar values force failure of continuous representability. |
| `select_indices`, `universal_mixture`, `scalar_mixture` | One sequence of indices works for every positive weighting and every closed test or continuous scalar evaluation, given the almost-sure label identities on the summands. |

The mixture theorems allow any second-countable label space. In the paper the labels are probabilities with the weak topology. The summand identities are proved there using generic points. The formalization does not construct an ergodic disintegration, prove Birkhoff's theorem or formalize the uniform Cesàro or Lie-group arguments.
