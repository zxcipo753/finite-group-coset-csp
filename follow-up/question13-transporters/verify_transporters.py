"""Exact finite checks for the permutation transport construction (stdlib only)."""
from collections import deque
from functools import lru_cache
from itertools import permutations, product
import json

# A three-element discriminator factor and an independent affine bit.
labels = tuple(product(range(3), range(2)))
bits = (0, 1)

def maltsev(a, b, c):
    return (c[0] if a[0] == b[0] else a[0], a[1] ^ b[1] ^ c[1])

def gauge(x, q):
    n, bit = q
    return (int(n == (x + 1) % 3) & bit) ^ int(n == x and x != 1)

def twist(x, a, b, c):
    return gauge(x, maltsev(a, b, c)) ^ gauge(x, a) ^ gauge(x, b) ^ gauge(x, c)

# The minimum word deliberately exchanges the two bit values on its image.
word = (((1, 0), (0, 1)), ((2, 0), (0, 0)))

def word_data(x, q):
    total = 0
    for a, b in word:
        total ^= twist(x, q, a, b)
        q = maltsev(q, a, b)
    return q, total

# Generate the full unary translation monoid, independently of the chosen word.
def check_rank():
    identity = tuple(range(len(labels)))
    generators = {tuple(labels.index(maltsev(q, a, b)) for q in labels)
                  for a, b in product(labels, repeat=2)}
    seen = {identity}
    todo = deque([identity])
    while todo:
        current = todo.popleft()
        for g in generators:
            image = tuple(g[t] for t in current)
            if image not in seen:
                seen.add(image)
                todo.append(image)
    selected = tuple(labels.index(word_data(0, q)[0]) for q in labels)
    assert selected in seen and len(set(selected)) == min(len(set(f)) for f in seen) == 2
    assert tuple(selected[t] for t in selected) != selected
    return len(seen)

v = (0, 0)
j = word_data(0, v)[0]
core = tuple(sorted({word_data(0, q)[0] for q in labels}))
points = tuple(product(core, bits))
index = {p: i for i, p in enumerate(points)}
base_point = index[(v, 0)]
perms = tuple(permutations(range(len(points))))
identity_perm = tuple(range(len(points)))
assert j != v

@lru_cache(None)
def encode(x, label, z):
    result = []
    for u, w in points:
        t = maltsev(u, j, label)
        image_label, shift = word_data(x, t)
        correction = twist(x, u, j, label) ^ shift ^ word_data(x, v)[1]
        result.append(index[(image_label, w ^ z ^ correction)])
    result = tuple(result)
    assert result in perms
    return result

edges = ((0, 1), (1, 2), (2, 0))
edge_types = tuple(product(bits, repeat=2))

def row(edge, kind, q):
    x, y = edge
    coefficient, constant = kind
    return (coefficient & q[1]) ^ constant ^ gauge(x, q) ^ gauge(y, q)

@lru_cache(None)
def row_relation(edge, kind):
    tuples = set()
    for q, z in product(labels, bits):
        tuples.add(((q, z), (q, z ^ row(edge, kind, q))))
    return tuples

@lru_cache(None)
def transporters(edge, kind):
    source, target = set(), set()
    for u, a in points:
        b = a ^ row(edge, kind, u)
        target.add((index[(u, a)], index[(u, b)]))
        source.add((index[(u, a)], index[(u, b ^ row(edge, kind, v))]))
    assert (base_point, base_point) in source
    out = {(p, q) for p, q in product(perms, repeat=2)
           if {(p[a], q[b]) for a, b in source} == target}
    x, y = edge
    for (q, z), (_, t) in row_relation(edge, kind):
        assert (encode(x, q, z), encode(y, q, t)) in out
    # Relations are Mal'tsev-compatible in the original, ungauged product.
    local = row_relation(edge, kind)
    for a, b, c in product(local, repeat=3):
        output = tuple((maltsev(s[0], t[0], u[0]), s[1] ^ t[1] ^ u[1] ^ twist(i,s[0],t[0],u[0]))
                       for i,s,t,u in zip(edge,a,b,c))
        assert output in local
    return out


def check_triangles():
    counts = {'unsatisfiable': 0, 'half_of_quotient_lifts': 0, 'all_quotient_lifts': 0}
    decoded = 0
    for types in product(edge_types, repeat=3):
        actual = {(q, z) for q in labels for z in product(bits, repeat=3)
                  if all(z[x] ^ z[y] == row(edge, kind, q)
                         for edge, kind in zip(edges, types) for x,y in (edge,))}
        encoded_rows = [transporters(e,t) for e,t in zip(edges, types)]
        solutions = set()
        for p,q in encoded_rows[0]:
            for s in perms:
                if (q,s) not in encoded_rows[1] or (s,p) not in encoded_rows[2]:
                    continue
                image = [points[t[base_point]] for t in (p,q,s)]
                assert len({a for a,_ in image}) == 1
                lifted = image[0][0], tuple(z for _,z in image)
                assert lifted in actual
                solutions.add(lifted)
                decoded += 1
        assert bool(actual) == bool(solutions)
        nlabels = len({q for q,_ in actual})
        counts[{0:'unsatisfiable', 3:'half_of_quotient_lifts',6:'all_quotient_lifts'}[nlabels]] += 1
    return counts, decoded

if __name__ == '__main__':
    monoid_size = check_rank()
    counts, decoded = check_triangles()
    assert counts == {'unsatisfiable':16, 'half_of_quotient_lifts':32, 'all_quotient_lifts':16}
    print(json.dumps({'quotient_size':len(labels), 'translation_monoid_size':monoid_size,
                      'minimum_rank':len(core), 'minimum_word_idempotent':False,
                      'variable_permutation_group_order':len(perms), 'triangle_instances':64,
                      'classification':counts, 'global_permutation_solutions_decoded':decoded,
                      'compatible_binary_relation_types_checked':12}, indent=2))
