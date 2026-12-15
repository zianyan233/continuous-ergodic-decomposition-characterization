# Exact finite checks

Run from the repository root with Python 3.9 or later.

```sh
python3 verification/check.py | diff -u verify.log -
```

The script uses integers and `fractions.Fraction`. It refuses optimized Python because the checks use assertions.

* For every permutation of one through five points, it enumerates every nonempty union of cycles, every observable with values in {−2, 1}, and slopes 0, 1/6, 1/2 and 3. The points have line coordinates 0, 1, 4, 9, 16, truncated to the chosen size. Common-period time averages are compared to the individual cycle means. Multiplying by the least common multiple of 6 and the possible cycle lengths clears denominators.
* For each instance it computes twice the claimed optimal radius and evaluates the envelope at every point. A separate Bellman–Ford routine tests the difference constraints on the points and an extra anchor. Each edge encodes an upper bound on a difference. Negative cycles detect infeasibility. All lengths and values are doubled, so the predicted optimum is integral. Even for arbitrary real potentials the optimal scaled radius is integral here. A simple negative cycle must use the anchor, enters and leaves it once, and therefore has two error terms and an even constant term. This makes the test one unit below the claimed bound exact.
* The same procedure covers all 81 assignments of three possible values to four constraints at three points for five slopes. Two constraints share a base point. At large slope twice the optimal error is the spread there.
* Periodic words with block lengths 1 through 128 check the exact component means, transitions and distance exponents in the binary shift for the metric given by 2 raised to the negative of the minimum absolute differing coordinate. The proof that the limiting error is 1/4 is in Example 3.2.
* In the horocycle calculation the program verifies the nilpotence index of the adjoint generator and compares its exponential polynomial to direct matrix conjugation for 41 parameters.

The finite checks do not establish an ergodic theorem, a weak limit or the representation-theoretic results.
