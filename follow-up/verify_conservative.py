"""Finite tests of the component replacement and of the obstruction after normalization."""
from itertools import combinations, combinations_with_replacement, product


def ternary_sections():
    # Values 0,1 form a semilattice block, while 2 is a separate block.
    # Class labels use majority. The surviving binary coordinates are affine.
    def inside(row):
        block = [a for a in row if a != 2]
        return min(block) if len(block) >= 2 else 2

    rows = [(x, y, z) for x, y, z in product(range(3), range(3), range(2))
            if (x == 2) == (y == 2)]
    position = {row: i for i, row in enumerate(rows)}
    closures = []
    for a, b, c in combinations_with_replacement(range(len(rows)), 3):
        triple = [rows[a], rows[b], rows[c]]
        x, y, z = zip(*triple)
        output = (inside(x), inside(y), sum(z) % 2)
        closures.append(((1 << a) | (1 << b) | (1 << c), 1 << position[output]))

    eligible = moved = fixed_outside = 0
    for mask in range(1, 1 << len(rows)):
        if any((mask & premise) == premise and not (mask & result)
               for premise, result in closures):
            continue
        relation = {row for i, row in enumerate(rows) if mask & (1 << i)}
        if not all({t[i] for t in relation} == set(range(n))
                   for i, n in enumerate((3, 3, 2))):
            continue
        active = {t for t in relation if t[0] != 2}
        if not all({t[i] for t in active} == {0, 1} for i in range(3)):
            continue
        if not any((0, 0, z) in active for z in (0, 1)):
            continue
        eligible += 1
        for row in relation:
            replacement = (0, 0, row[2]) if row[0] != 2 else row
            assert replacement in relation, (relation, row)
            moved += replacement != row
            fixed_outside += row[0] == 2
    assert eligible and moved and fixed_outside
    return (1 << len(rows)) - 1, eligible, moved, fixed_outside


def cycle_operation(a, b, c):
    distinct = {a, b, c}
    if len(distinct) != 2:
        return a
    return next(x for x in distinct if (x + 1) % 3 in distinct)


def normalized_obstruction():
    points = list(product(range(2), range(3)))
    graph = {(a, a[0]) for a in points}

    def w(x, y, z):
        return ((x[0] + y[0] + z[0]) % 2, cycle_operation(x[1], y[1], z[1]))

    for a, b in product(points, repeat=2):
        assert w(a, a, a) == a
        assert w(a, a, b) == w(a, b, a) == w(b, a, a)
    for x, y, z in product(points, repeat=3):
        assert (w(x, y, z), (x[0] + y[0] + z[0]) % 2) in graph

    for size in (1, 2):
        for subset in combinations(range(3), size):
            assert any((b + 1) % 3 == a
                       for a in subset for b in set(range(3)) - set(subset))
    block = [a for a in points if a[1] < 2]
    minimal = [a for a in block if a[1] == 0]
    for row in product(block, repeat=3):
        if sum(a in minimal for a in row) >= 2:
            assert w(*row) in minimal
    for g in minimal:
        assert any((g, value) not in graph for a, value in graph if a in block)
    assert w((0, 0), (0, 0), (1, 1)) == (1, 0)
    return len(points), len(graph), len(minimal)


def quotient_relations(colours, bits):
    """Enumerate subuniverses by closure and compare their actual and predicted tuples."""
    sizes = (3,) * colours + (2,) * bits
    rows = list(product(*(range(n) for n in sizes)))
    index = {row: i for i, row in enumerate(rows)}
    # Several permutations of a triple can have distinct outputs at the three-colour sort.
    rules = {}
    for i, a in enumerate(rows):
        for j, b in enumerate(rows):
            for k, c in enumerate(rows):
                out = tuple(cycle_operation(a[pos], b[pos], c[pos]) if pos < colours
                            else (a[pos] + b[pos] + c[pos]) % 2 for pos in range(len(sizes)))
                premises = (1 << i) | (1 << j) | (1 << k)
                rules[premises] = rules.get(premises, 0) | (1 << index[out])
    rules = [(pre, out & ~pre) for pre, out in rules.items() if out & ~pre]

    def closure(seed):
        while True:
            enlarged = seed
            for pre, out in rules:
                if (enlarged & pre) == pre:
                    enlarged |= out
            if enlarged == seed:
                return seed
            seed = enlarged

    current = 0
    counted = full = graphs = correlated = 0
    all_mask = (1 << len(rows)) - 1
    while True:
        counted += 1
        relation = {row for i, row in enumerate(rows) if current & (1 << i)}
        if all({t[i] for t in relation} == set(range(n)) for i, n in enumerate(sizes)):
            full += 1
            affine = {t[colours:] for t in relation}
            pairs = {}
            for i, j in combinations(range(colours), 2):
                ab = {(t[i], t[j]) for t in relation}
                if len(ab) == 3:  # subdirect on two three-element sets, hence a bijection
                    pairs[i, j] = ab
            expected = {t for t in rows if t[colours:] in affine and
                        all((t[i], t[j]) in edges for (i, j), edges in pairs.items())}
            assert relation == expected
            graphs += bool(pairs)
            correlated += len(affine) < 2 ** bits
        if current == all_mask:
            break
        # NextClosure in lectic order. The prefix before i must stay fixed.
        for i in reversed(range(len(rows))):
            bit = 1 << i
            if not current & bit:
                prefix = current & (bit - 1)
                candidate = closure(prefix | bit)
                if candidate & (bit - 1) == prefix:
                    current = candidate
                    break
        else:
            raise AssertionError("a nonfinal closed set has no successor")
    return counted, full, graphs, correlated


def congruences_of_twist():
    """Restricted-growth strings enumerate the partitions of the six-element set."""
    def partitions(prefix):
        if len(prefix) == 6:
            yield prefix
        else:
            for label in range(max(prefix) + 2):
                yield from partitions(prefix + (label,))

    points = list(product(range(2), range(3)))
    table = []
    for i, j, k in product(range(6), repeat=3):
        a, b, c = points[i], points[j], points[k]
        extra = int((a[1], b[1], c[1]) == (0, 1, 2))
        output = (a[0] ^ b[0] ^ c[0] ^ extra, cycle_operation(a[1], b[1], c[1]))
        table.append((i, j, k, points.index(output)))
    congruences = []
    total = 0
    for blocks in partitions((0,)):
        total += 1
        quotient = {}
        for i, j, k, out in table:
            key = (blocks[i], blocks[j], blocks[k])
            if quotient.setdefault(key, blocks[out]) != blocks[out]:
                break
        else:
            congruences.append(blocks)
    assert total == 203
    assert congruences == [(0,) * 6, (0, 1, 2, 0, 1, 2), tuple(range(6))]
    return total


def affine_lift_cycles(p):
    """Triangle lifts where the local right-hand sides genuinely depend on colour."""
    arity = p + 1
    shift = (1, 0, 0)

    def colour(values):
        used = set(values)
        if len(used) != 2:
            return values[0]
        return next(i for i in used if (i + 1) % 3 in used)

    def twist(values):
        first = values[0]
        rotation = values[:3] == (first, (first + 1) % 3, (first + 2) % 3)
        return (int(rotation) + shift[colour(values)] - sum(shift[c] for c in values)) % p

    def rhs(c, offset):
        return (shift[(c + 1) % 3] - shift[c] + offset) % p

    assert len({rhs(c, 0) for c in range(3)}) > 1
    for c, d in product(range(3), repeat=2):
        assert twist((c,) * arity) == 0
        exceptional = {(c,) * i + (d,) + (c,) * (arity - 1 - i) for i in range(arity)}
        assert len({(colour(v), twist(v)) for v in exceptional}) == 1
    # The graph of colour rotation with vector shift rhs is invariant. After
    # cancelling input vectors only the following identity needs checking.
    for colours in product(range(3), repeat=arity):
        rotated = tuple((c + 1) % 3 for c in colours)
        assert colour(rotated) == (colour(colours) + 1) % 3
        for d in range(p):
            assert (twist(colours) + rhs(colour(colours), d) - twist(rotated)
                    - sum(rhs(c, d) for c in colours)) % p == 0
    count = 0
    for offsets in product(range(p), repeat=3):
        for root in range(3):
            right = tuple(rhs((root + i) % 3, offsets[i]) for i in range(3))
            assert sum(right) % p == sum(offsets) % p
            soluble = any(all((bits[(i + 1) % 3] - bits[i] - right[i]) % p == 0
                              for i in range(3))
                          for bits in product(range(p), repeat=3))
            assert soluble == (sum(offsets) % p == 0)
            count += 1
    return count


def check_affine_recursion():
    checked = 0
    for a, b, steps, r in product((1, 3, 19), (0, 14), range(7), (1, 2, 7)):
        slope, intercept = a + steps, b + steps
        for _ in range(steps):
            slope, intercept = 2 * slope + 2, intercept + 1
        explicit = ((2 ** steps * (a + steps + 2) - 2) * r + b + 2 * steps)
        assert slope * r + intercept == explicit
        checked += 1
    return checked


if __name__ == "__main__":
    tested, eligible, moved, outside = ternary_sections()
    print(f"{tested} ternary supports checked; {eligible} satisfy all hypotheses; "
          f"{moved} changed tuples and {outside} inactive tuples validated.")
    size, graph_size, bad = normalized_obstruction()
    print(f"The {size}-element normalized-domain construction preserves all {graph_size} "
          f"graph pairs; both choices ({bad}) in the minimal block fail as replacements.")
    for config in ((2, 1), (1, 3)):
        total, direct, graphs, affine = quotient_relations(*config)
        assert direct and (graphs if config[0] == 2 else affine)
        print(f"{config[0]} colour and {config[1]} affine positions: {total} closed relations, "
              f"{direct} subdirect, {graphs} with an isomorphism graph, "
              f"{affine} with a proper affine projection. All decompositions matched.")
    print(f"All {congruences_of_twist()} partitions of the twisted six-element algebra "
          "give exactly the three claimed congruences.")
    for p in (2, 3, 5):
        print(f"At p={p}, verified all graph identities and {affine_lift_cycles(p)} "
              "triangle lifting decisions against exhaustive vector search.")
    print(f"The affine recurrence matched the closed form in {check_affine_recursion()} cases.")
