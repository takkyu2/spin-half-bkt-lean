#!/usr/bin/env python3
"""Independent rational Taylor check of the Gibbs trace, seams and two probes.

The trace is divided by 2^(N*N).  At a site the ordered hops must alternate
and return to the starting occupation. The first visit then fixes that site's
initial occupation. All other sites are free. This enumerates full microscopic
words and never discretizes temperature. No part of the Lean proof reads it.
"""

from fractions import Fraction as Q
from math import factorial


def check(condition, label):
    if not condition:
        raise ValueError(label)


def bonds(n):
    # u, v are single-bit source and destination masks in the occupation basis.
    out = {}
    for x in range(n):
        for y in range(n):
            u = 1 << (x*n+y)
            out[u] = []
            for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                wx, tx = divmod(x+dx, n)
                wy, ty = divmod(y+dy, n)
                v = 1 << (tx*n+ty)
                out[u].append((u, v, dx, dy, wx, wy, x))
    return out


def coefficient(n, k):
    out = bonds(n)
    arcs = [a for opts in out.values() for a in opts]
    check(len(arcs) == 4*n*n, "directed bonds")
    net = [0]*n
    # Z, x and y seam curvature, loss at pi/2 and the cosine coefficients.
    acc = [0]*(5+n//2)
    count = 0

    def visit(left, seen, start, now, distance, xflux, yflux):
        nonlocal count
        if not left:
            if start != now:
                return
            check((distance, sum(net)) == (n*xflux, n*yflux), "closed word")
            # Factor out a common 2^(-2k) so all sums remain integers.
            w = 1 << (2*k-seen.bit_count())
            count += 1
            acc[0] += w
            acc[1] += w*xflux*xflux
            acc[2] += w*yflux*yflux
            acc[3] += w*(1-(1, 0, -1, 0)[yflux % 4])
            for x, j in enumerate(net):
                if j:
                    for y, h in enumerate(net):
                        d = abs(x-y)
                        acc[4+min(d, n-d)] += w*j*h
            return
        plus, minus = now & ~start, start & ~now
        needed = plus.bit_count()
        if needed > left or (not needed and left == 1):
            return
        if not seen:
            # Fix the first source by translation. The seam flux of a closed
            # word and the sum of the cosine and sine squares are invariant.
            candidates = out[1]
        elif needed == left:
            # All remaining hops must pair existing surpluses and deficits.
            candidates = []
            while plus:
                bit = plus & -plus
                candidates.extend(a for a in out[bit] if a[1] & minus)
                plus ^= bit
        else:
            candidates = arcs
        for u, v, dx, dy, wx, wy, col in candidates:
            if (u & seen & ~now) or (v & now):
                continue
            net[col] += dy
            visit(left-1, seen | u | v, start | (u & ~seen), (now & ~u) | v,
                  distance+dx, xflux+wx, yflux+wy)
            net[col] -= dy

    visit(k, 0, 0, 0, 0, 0, 0)
    # Each hop has coefficient b/2. A probe includes 1/N on each vertical edge.
    factor = Q(n*n, (1 << (3*k))*factorial(k))
    z, ux, uy, drop = (a*factor for a in acc[:4])
    coeffs = tuple(a*factor/(n*n) for a in acc[4:])
    check(ux == uy and sum(coeffs) == uy, "rotation and F(0) = U")
    return count*n*n, z, uy, drop, coeffs


def run(n):
    # Under this truncation, ratios by Z have the same nonzero response
    # coefficients as their numerators: Z starts at 1+O(b^2), responses at b^4.
    check(n in (4, 5), "Taylor truncation")
    print(f"N={n}  k  closed_words  Z/2^(N^2)  U  d  F[1,cos(q),cos(2q)]")
    for k in range(1, 6):
        count, z, u, drop, f = coefficient(n, k)
        if k == 1:
            check(z == 0, "no linear term")
        if k == 2:
            check(z == Q(n*n, 8), "bond normalization")
            # d/db log Z = 2N^2 G(e1) by translation and spatial symmetry.
            check(z / (n*n) == Q(1, 8), "nearest-neighbor slope")
        winding = Q(2*n, 4**n) if k == n else Q(0)
        square = Q(1, 64) if k == 4 else Q(0)
        check(u == drop == winding, "seam response coefficient")
        check(f == (winding+square, -square, 0), "transverse coefficient")
        print("   ", k, count, z, u, drop, "[" + ", ".join(map(str, f)) + "]")


if __name__ == "__main__":
    for size in (4, 5):
        run(size)
    print("Exact microscopic trace coefficients through degree 5 passed.")
