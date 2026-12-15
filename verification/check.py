"""Exact, dependency-free finite checks for Continuous Ergodic Decompositions."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import lcm


def cycles(p):
    seen = set()
    for x in range(len(p)):
        if x in seen:
            continue
        y, orbit = x, []
        while y not in seen:
            seen.add(y)
            orbit.append(y)
            y = p[y]
        assert y == x
        yield orbit


def feasible(n, constraints, distances, slope, error):
    """Difference constraints via Bellman-Ford. The anchor is node n."""
    edges = [(i, j, slope * distances[i][j]) for i in range(n) for j in range(n)]
    for x, y in constraints:
        edges.append((n, x, y + error))
        edges.append((x, n, -y + error))
    d = [0] * (n + 1)
    for _ in range(n + 1):
        moved = False
        for i, j, c in edges:
            if d[j] > d[i] + c:
                d[j] = d[i] + c
                moved = True
        if not moved:
            return True
    return False


def certify(n, constraints, distances, slope):
    # Use twice the input units so that the half-gap is integral.
    r = max(y - z - slope * distances[i][j]
            for i, y in constraints for j, z in constraints)
    data = [(x, 2 * y) for x, y in constraints]
    L = 2 * slope
    u = [min(y + r + L * distances[i][x] for x, y in data) for i in range(n)]
    assert max(abs(u[i] - y) for i, y in data) == r
    assert all(abs(u[i] - u[j]) <= L * distances[i][j]
               for i in range(n) for j in range(n))
    assert feasible(n, data, distances, L, r)
    assert not feasible(n, data, distances, L, r - 1)
    return r


def finite_systems():
    count = 0
    for n in range(1, 6):
        # Coordinates 0, 1, 4, 9, 16. All values and slopes scaled by scale.
        d = [[abs(i*i - j*j) for j in range(n)] for i in range(n)]
        scale = lcm(6, *range(1, n + 1))
        for p in permutations(range(n)):
            orbits = list(cycles(p))
            for f in product((-2, 1), repeat=n):
                P = [None] * n
                for orbit in orbits:
                    value = sum(f[i] for i in orbit) * scale // len(orbit)
                    for x in orbit:
                        P[x] = value
                # Independently use a whole common period.
                for x in range(n):
                    y, total = x, 0
                    for _ in range(scale):
                        total += f[y]
                        y = p[y]
                    assert y == x and total == P[x]
                for mask in range(1, 1 << len(orbits)):
                    data = [(x, P[x]) for i, orbit in enumerate(orbits)
                            if mask >> i & 1 for x in orbit]
                    for L in (0, scale // 6, scale // 2, 3 * scale):
                        certify(n, data, d, L)
                        count += 1
    return count


def collisions():
    # One base point can have more than one label in a limiting graph.
    d = [[0, 1, 3], [1, 0, 2], [3, 2, 0]]
    trials = 0
    for values in product((-3, 0, 2), repeat=4):
        data = list(zip((0, 0, 1, 2), values))
        for L in (0, 1, 2, 5, 17):
            radius = certify(3, data, d, L)
            if L >= 5:
                assert radius == abs(values[0] - values[1])
            trials += 1
    return trials


def periodic_witness():
    # Periodic orbits (0^m 1^m)^infinity and the two fixed points.
    for m in range(1, 129):
        word = [0]*m + [1]*m
        assert Q(sum(word), len(word)) == Q(1, 2)
        assert sum(word[i] != word[i-1] for i in range(len(word))) == 2
        for bit in (0, 1):
            center = bit*m + (m-1)//2
            radius = min(abs(i-center) for i in range(len(word)) if word[i] != bit)
            radius = min(radius, min(abs(i-center+len(word)*j)
                                     for i in range(len(word)) if word[i] != bit
                                     for j in (-1, 1)))
            assert radius == (m+1)//2
            # Independent minimum-distance computation over the whole orbit.
            depth = max(next(k for k in range(m+1)
                             if word[(j-k) % (2*m)] != bit or word[(j+k) % (2*m)] != bit)
                        for j in range(2*m))
            assert depth == radius
            gap = abs(Q(sum(word), 2*m) - bit)
            for slope in (0, 1, 3):
                lower = max(Q(0), (gap - Q(slope, 2**depth))/2)
                assert lower == max(Q(0), Q(1, 4) - Q(slope, 2**(((m+1)//2)+1)))
            # u(x) = 1/4 + x_0/2 attains continuous error 1/4.
            assert abs(Q(1, 4) + Q(bit, 2) - bit) == Q(1, 4)
            assert max(abs(Q(1, 4) + Q(z, 2) - Q(1, 2)) for z in word) == Q(1, 4)


def multiply(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b)) for row in a)


def horocycle():
    # Differential on sl(2) in basis E, H, F and conjugation in SL(2).
    E, H, F = ((0, 1), (0, 0)), ((1, 0), (0, -1)), ((0, 0), (1, 0))
    N = ((0, -2, 0), (0, 0, 1), (0, 0, 0))
    N2 = multiply(N, N)
    assert N2[0][2] == -2
    assert not any(any(row) for row in multiply(N2, N))
    for t in map(Q, range(-20, 21)):
        u, v = ((1, t), (0, 1)), ((1, -t), (0, 1))
        for j, x in enumerate((E, H, F)):
            a = multiply(multiply(u, x), v)
            assert a[1][1] == -a[0][0]
            assert (a[0][1], a[0][0], a[1][0]) == tuple(
                int(i == j) + t*N[i][j] + t*t*N2[i][j]/2 for i in range(3))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization flags")
    print("Permutation systems through five points, exact slope tests:", finite_systems())
    print("Multivalued closed relations, exact slope tests:", collisions())
    periodic_witness()
    print("Periodic and fixed orbit separation, block lengths 1 through 128: PASS")
    horocycle()
    print("Horocycle adjoint polynomial, nilpotence and 41 evaluations: PASS")
    print("All finite checks passed.")
