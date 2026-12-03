"""Check the action-kernel lemma after dropping its equal-index hypothesis.

The three unordered pairings of four letters form an affine line over F3.
Label its points 0, 1, 2. The displacement of 0 is a crossed homomorphism.
The two modules are the multiplier on this line and the augmentation module
in the permutation representation on four letters. Arithmetic is exact.
"""
from itertools import permutations, product
import json

PERMS = list(permutations(range(4)))
IDENTITY = tuple(range(4))
MATCHINGS = (
    ((0, 1), (2, 3)),
    ((0, 2), (1, 3)),
    ((0, 3), (1, 2)),
)


def compose(g, h):
    return tuple(g[i] for i in h)


def matching_action(g):
    result = []
    for matching in MATCHINGS:
        image = tuple(sorted(tuple(sorted((g[i], g[j]))) for i, j in matching))
        result.append(MATCHINGS.index(image))
    return tuple(result)


def permute_vector(g, vector):
    result = [0] * 4
    for i, j in enumerate(g):
        result[j] = vector[i]
    return tuple(result)


def span_size(vectors):
    zero = (0,) * 4
    span = {zero}
    for v in vectors:
        if v not in span:
            span = {tuple((a + c*b) % 3 for a, b in zip(s, v))
                    for s in span for c in range(3)}
    return len(span)


def main():
    augmentation = [v for v in product(range(3), repeat=4) if sum(v) % 3 == 0]
    actions = {g: matching_action(g) for g in PERMS}
    displacement = {g: t[0] for g, t in actions.items()}
    multiplier = {g: (t[1] - t[0]) % 3 for g, t in actions.items()}
    assert len(set(actions.values())) == 6
    for g, t in actions.items():
        assert all(t[i] == (displacement[g] + multiplier[g]*i) % 3 for i in range(3))
        for h in PERMS:
            gh = compose(g, h)
            assert multiplier[gh] == multiplier[g] * multiplier[h] % 3
            assert displacement[gh] == (displacement[g] + multiplier[g]*displacement[h]) % 3
    nonzero = [v for v in augmentation if any(v)]
    assert all(span_size(permute_vector(g, v) for g in PERMS) == 27 for v in nonzero)
    root = {g for g in PERMS if multiplier[g] == 1}
    faithful = {g for g in PERMS if all(permute_vector(g,v) == v for v in augmentation)}
    assert faithful == {IDENTITY} and len(root) == 12
    root_image = sorted({displacement[g] for g in root})
    joint_image = sorted({displacement[g] for g in root & faithful})
    assert root_image == [0, 1, 2] and joint_image == [0]
    print(json.dumps(dict(group_order=len(PERMS), field=3, checked_cocycle_pairs=len(PERMS)**2,
                          augmentation_nonzero_vectors=len(nonzero), augmentation_orbit_span_size=27,
                          kernel_indices=[len(PERMS)//len(root), len(PERMS)//len(faithful)],
                          selected_kernel_image=root_image, joint_kernel_image=joint_image), indent=2))


if __name__ == "__main__":
    main()

