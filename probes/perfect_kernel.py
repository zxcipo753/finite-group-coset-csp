"""A perfect group with a nonzero crossed homomorphism and distinct coordinate kernels."""
import itertools
import json

PRIME = 7
IDENTITY = (1, 0, 0, 1)


def multiply(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return tuple(x % PRIME for x in (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h))


def inverse(matrix):
    a, b, c, d = matrix
    return (d, -b % PRIME, -c % PRIME, a)


def generated_by(generators):
    found = {IDENTITY}
    pending = [IDENTITY]
    while pending:
        matrix = pending.pop()
        for generator in generators:
            child = multiply(matrix, generator)
            if child not in found:
                found.add(child)
                pending.append(child)
    return found


def action(matrix, vector):
    a, b, c, d = matrix
    x, y = vector
    return ((a*x+b*y) % PRIME, (c*x+d*y) % PRIME)


def main():
    sl = {m for m in itertools.product(range(PRIME), repeat=4)
          if (m[0]*m[3]-m[1]*m[2]) % PRIME == 1}
    elementary = [(1,1,0,1), (1,0,1,1)]
    diagonal = (2, 0, 0, 4)
    commutators = [multiply(multiply(diagonal, u), multiply(inverse(diagonal), inverse(u)))
                   for u in elementary]
    assert generated_by(commutators) == sl
    vectors = set(itertools.product(range(PRIME), repeat=2))
    orbit = {action(g, (1,0)) for g in sl}
    assert orbit == vectors - {(0,0)}
    minus_identity = (PRIME-1,0,0,PRIME-1)
    changes = {tuple((a-b) % PRIME for a, b in zip(action(minus_identity,v),v)) for v in vectors}
    assert changes == vectors
    # H = V ⋊ (SL2(7) × SL2(7)), acting on V through the first factor.
    # d(v,a,b)=v; ker rho_1 and ker rho_2 both contain every pure translation.
    # The second SL2 acts trivially, and its full group is in the root kernel.
    print(json.dumps(dict(field=PRIME, perfect_factor_order=len(sl),
                          subgroup_generated_by_commutators=len(generated_by(commutators)),
                          nonzero_vector_orbit=len(orbit), translation_module_order=len(vectors),
                          perfect_group_order=len(vectors)*len(sl)**2,
                          coordinate_kernel_index=len(sl),
                          kernel_intersection_order=len(vectors),
                          commutator_discrepancy_image_order=len(changes)), indent=2))


if __name__ == "__main__":
    main()

