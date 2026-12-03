"""Exact finite checks for Local moments and central lifting (Python standard library)."""

from itertools import combinations, permutations, product
import json


def contexts(size, width):
    return [u for k in range(min(width, size) + 1) for u in combinations(range(size), k)]


def project(row, scope):
    return tuple(row[i] for i in scope)


def rank(rows, prime):
    """Sparse Gaussian elimination over a prime field; pivots are normalized."""
    pivots = {}
    for raw in rows:
        row = {i: v % prime for i, v in raw.items() if v % prime}
        while row:
            i = max(row)
            scale = row[i]
            if i not in pivots:
                inv = pow(scale, prime - 2, prime)
                pivots[i] = {j: v * inv % prime for j, v in row.items()}
                break
            for j, v in pivots[i].items():
                value = (row.get(j, 0) - scale * v) % prime
                if value:
                    row[j] = value
                else:
                    row.pop(j, None)
    return len(pivots)


def moment_dimensions(solutions, width, target, prime):
    """Compare the whole local image with the whole global marginal image."""
    scopes = contexts(len(solutions[0]), width)
    tables = {u: sorted({project(row, u) for row in solutions}) for u in scopes}
    indices = {}
    for u in scopes:
        for a in tables[u]:
            indices[u, a] = len(indices)
    low = {i for (u, _), i in indices.items() if len(u) <= target}
    equations = []
    for u in scopes:
        for j in range(len(u)):
            v = u[:j] + u[j + 1:]
            rows = {b: {indices[v, b]: 1} for b in tables[v]}
            for a in tables[u]:
                rows[a[:j] + a[j + 1:]][indices[u, a]] = -1
            equations.extend(rows.values())
    high_only = ({i: val for i, val in row.items() if i not in low} for row in equations)
    local_dim = len(low) - rank(equations, prime) + rank(high_only, prime)
    global_columns = (
        {indices[u, project(row, u)]: 1 for u in scopes if len(u) <= target}
        for row in solutions
    )
    global_dim = rank(global_columns, prime)
    assert local_dim >= global_dim
    return {"p": prime, "width": width, "test_arity": target,
            "local_image": local_dim, "global_image": global_dim}


def matmul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return ((a*e + b*g) % 5, (a*f + b*h) % 5, (c*e + d*g) % 5, (c*f + d*h) % 5)


def inv(x):
    a, b, c, d = x
    return (d, -b % 5, -c % 5, a)


def minus(x):
    return tuple(-v % 5 for v in x)


def psl(x):
    return min(x, minus(x))


def double_cover():
    mats = [x for x in product(range(5), repeat=4) if (x[0]*x[3] - x[1]*x[2]) % 5 == 1]
    group = {psl(x) for x in mats}
    one = (1, 0, 0, 1)
    involutions = {x for x in group if x != one and psl(matmul(x, x)) == one}
    flags = set()
    for x, y in combinations(involutions, 2):
        z = psl(matmul(x, y))
        if z in involutions:
            flags.add(frozenset((one, x, y, z)))
    assert (len(mats), len(group), len(involutions), len(flags)) == (120, 60, 15, 5)
    base = min(flags, key=lambda f: sorted(f))

    def label(x):
        return frozenset(psl(matmul(matmul(x, u), inv(x))) for u in base)

    labels = {x: label(x) for x in mats}
    reps = {f: next(x for x in mats if labels[x] == f) for f in flags}
    reps[base] = one
    assert sum(labels[x] == base for x in group) == 12
    # Two lifts sharing a projective image, its explicit observation, and an independent bit.
    solutions = [(x, y, psl(x), b) for x in mats for y in (x, minus(x)) for b in (0, 1)]
    residual = {row for row in solutions if labels[row[0]] == base}
    assert (len(solutions), len(residual)) == (480, 96)
    for u in contexts(4, 4):
        visible = any(i < 3 for i in u)
        image = {}
        for x, y, q, b in solutions:
            observed = project((x, y, q, b), u)
            f = labels[x]
            rep = reps[f]
            xo, yo = matmul(inv(rep), x), matmul(inv(rep), y)
            residue = (xo, yo, psl(xo), b)
            assert residue in residual
            assert (matmul(rep, xo), matmul(rep, yo)) == (x, y)
            value = (f if visible else None, project(residue, u))
            assert image.setdefault(observed, value) == value
        expected = set(product(flags if visible else [None], {project(r, u) for r in residual}))
        assert set(image.values()) == expected and len(image) == len(expected)
    # Independent simple factors and a coordinate that sees both at once.
    independent = [(a, b, (a, b)) for a, b in product(group, repeat=2)]
    fixed = [(a, b, (a, b)) for a, b, _ in independent if labels[a] == labels[b] == base]
    for u in contexts(3, 3):
        seen = sorted(({0} if 0 in u else set()) | ({1} if 1 in u else set())
                      | ({0, 1} if 2 in u else set()))
        chart = {}
        for a, b, pair in independent:
            fa, fb = labels[a], labels[b]
            ra = psl(matmul(inv(reps[fa]), a))
            rb = psl(matmul(inv(reps[fb]), b))
            record = (project((fa, fb), seen), project((ra, rb, (ra, rb)), u))
            assert chart.setdefault(project((a, b, pair), u), record) == record
        expected = set(product(product(flags, repeat=len(seen)), {project(row, u) for row in fixed}))
        assert set(chart.values()) == expected and len(chart) == len(expected)
    # In (A5 x A5) : C2 the two simple factors form one conjugation orbit.
    # The base flag on both factors is identical; swapping fixes that flag.
    def act(g, f):
        return frozenset(psl(matmul(matmul(g, u), inv(g))) for u in f)
    moves = {(g, f): act(g, f) for g in group for f in flags}
    wreath_entries = set()
    for a, b, swap in product(group, group, (0, 1)):
        fa, fb = labels[a], labels[b]
        ra = psl(matmul(inv(reps[fa]), a))
        rb = psl(matmul(inv(reps[fb]), b))
        assert labels[ra] == labels[rb] == base
        if swap:
            # Check the action on the whole flag orbit, including its transposition.
            for f, g in product(flags, repeat=2):
                assert moves[a, g] == moves[psl(reps[fa]), moves[ra, g]]
                assert moves[b, f] == moves[psl(reps[fb]), moves[rb, f]]
        wreath_entries.add(((fa, fb), (ra, rb, swap)))
    assert len(wreath_entries) == 7200
    assert len({v for v, _ in wreath_entries}) == 25
    assert len({b for _, b in wreath_entries}) == 288
    dims = [moment_dimensions(solutions, 2, 1, p) for p in (2, 3)]
    assert all(row["local_image"] == row["global_image"] for row in dims)
    return {"matrices": len(mats), "projective_classes": len(group), "flags": len(flags),
            "normalizer": 12, "global_rows": len(solutions), "residual_rows": len(residual),
            "verified_contexts": 16, "independent_block_contexts": 8,
            "wreath_group": 7200, "wreath_flags": 25, "wreath_stabilizer": 288, "ranks": dims}


def loop_product(x, y):
    # The two high bits are the quotient and the low bit is central.
    a, b = x >> 1, y >> 1
    twist = (a & 1) & (a >> 1) & (b & 1)
    return ((a ^ b) << 1) | ((x ^ y ^ twist) & 1)


def nilpotent_loop():
    elements = range(8)
    prod_table = [[loop_product(x, y) for y in elements] for x in elements]
    assert all(set(row) == set(elements) for row in prod_table)
    assert all(set(col) == set(elements) for col in zip(*prod_table))
    assert all(prod_table[0][x] == prod_table[x][0] == x for x in elements)
    nonassoc = [(x, y, z) for x, y, z in product(elements, repeat=3)
                if loop_product(loop_product(x, y), z) != loop_product(x, loop_product(y, z))]
    assert nonassoc and all(x >> 1 and y >> 1 and z >> 1 for x, y, z in nonassoc)
    assert all(loop_product(1, x) == loop_product(x, 1) for x in elements)

    def maltsev(x, y, z):
        div = next(a for a in elements if prod_table[a][y] == x)
        return prod_table[div][z]

    assert all(maltsev(x, x, y) == y and maltsev(y, x, x) == y
               for x, y in product(elements, repeat=2))
    assert all(maltsev(x, y, z) >> 1 == (x ^ y ^ z) >> 1
               for x, y, z in product(elements, repeat=3))
    # A ternary graph of a quotient homomorphism; a fourth variable is free.
    solutions = [(x, y, (x ^ y) >> 1, bit) for x, y, bit in product(elements, elements, (0, 1))]
    dims = [moment_dimensions(solutions, b, d, p)
            for p in (2, 3) for b, d in ((2, 1), (3, 1), (3, 2), (4, 2))]
    excess = {(v["p"], v["width"], v["test_arity"]): v["local_image"] - v["global_image"]
              for v in dims if v["local_image"] != v["global_image"]}
    assert excess == {(2, 2, 1): 2, (2, 3, 2): 2}
    return {"nonassociative_triples": len(nonassoc), "first_triple": nonassoc[0],
            "global_rows": len(solutions), "ranks": dims}


def conditional_heap():
    perms = list(permutations(range(3)))
    def compose(x, y):
        return tuple(x[j] for j in y)
    def invert(x):
        return tuple(x.index(j) for j in range(3))
    h = {(a, b, c): perms.index(compose(compose(x, invert(y)), z))
         for a, x in enumerate(perms) for b, y in enumerate(perms) for c, z in enumerate(perms)}

    def operation(x, y, z):
        return (h[x[0], y[0], z[0]], h[x[1], y[1], z[1]] if x[0] == y[0] else x[1])
    def transport(x, y):
        return operation(x, y, operation(y, x, y))
    carrier = list(product(range(6), repeat=2))
    for x, y, z in product(carrier, repeat=3):
        actual = transport(operation(x, transport(y, x), z), operation(x, y, z))
        assert actual == (h[x[0], y[0], z[0]], h[x[1], y[1], z[1]])

    def binary_gate(x, y):
        return (x[0] ^ y[0], x[1] ^ (y[1] if x[0] == 0 else 0))
    degrees = []
    for t in range(1, 10):
        anf = []
        for mask in range(1 << (t + 1)):
            y = (0, mask >> t)
            for i in range(t):
                x = ((mask >> i) & 1, 0)
                y = binary_gate(x, binary_gate(x, y))
            assert y[0] == 0
            anf.append(y[1])
        for i in range(t + 1):
            for mask in range(1 << (t + 1)):
                if mask & (1 << i):
                    anf[mask] ^= anf[mask ^ (1 << i)]
        degree = max(bin(mask).count("1") for mask, val in enumerate(anf) if val)
        assert degree == t + 1
        degrees.append(degree)
    return {"S3_times_S3_triples": len(carrier)**3, "boolean_degrees": degrees}


if __name__ == "__main__":
    print(json.dumps({"double_cover": double_cover(), "eight_element_loop": nilpotent_loop(),
                      "conditional_heap": conditional_heap()}, indent=2))
