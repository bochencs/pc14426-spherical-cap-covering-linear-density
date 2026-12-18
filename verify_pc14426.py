"""Offline exact checks for the cap density argument. Run with python3 -I -B.

Checks polynomial identities on all coefficients and integrates polynomial
marginals in sample odd dimensions. The geometric proof is in PROOF.md.
"""
from fractions import Fraction as Q
from math import comb


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def add(p, q):
    out = p.copy()
    for key, val in q.items():
        out[key] = out.get(key, 0) + val
    return {k: v for k, v in out.items() if v}


def mul(p, q):
    out = {}
    for i, v in p.items():
        for j, w in q.items():
            key = tuple(x + y for x, y in zip(i, j, strict=True))
            out[key] = out.get(key, 0) + v*w
    return {k: v for k, v in out.items() if v}


def scale(c, p):
    return {k: c*v for k, v in p.items() if c*v}


def partial(p, i):
    out = {}
    for key, v in p.items():
        if key[i]:
            idx = list(key)
            idx[i] -= 1
            out[tuple(idx)] = key[i]*v
    return out


def variable(i, n):
    return {tuple(int(i == j) for j in range(n)): 1}


def check_cone(d):
    # Formal independent off-diagonal entries of a symmetric Gram matrix.
    pairs = [(i, j) for i in range(d) for j in range(i + 1, d)]
    n = d + len(pairs)
    t = [variable(i, n) for i in range(d)]
    r = t.copy()
    quadratic = {}
    for i in range(d):
        quadratic = add(quadratic, mul(t[i], t[i]))
    norm = quadratic.copy()
    for k, (i, j) in enumerate(pairs):
        g = variable(d + k, n)
        r[i] = add(r[i], mul(g, t[j]))
        r[j] = add(r[j], mul(g, t[i]))
        norm = add(norm, scale(2, mul(g, mul(t[i], t[j]))))
    div, flux, fourth = {}, {}, {}
    for i in range(d):
        component = mul(mul(t[i], t[i]), r[i])
        check(all(key[i] >= 2 for key in component), 'flat side')
        div = add(div, partial(component, i))
        # Normal component against y is half the derivative of |y|^2.
        flux = add(flux, mul(component, scale(Q(1, 2), partial(norm, i))))
        p = mul(t[i], r[i])
        fourth = add(fourth, mul(p, p))
    check(div == add(scale(2, norm), quadratic), 'divergence')
    check(flux == fourth, 'spherical flux')


def check_polynomials():
    # Indeterminates r,a,b,t,k,H,z and 1.
    r, a, b, t, k, h, z = (variable(i, 7) for i in range(7))
    one = {(0,)*7: 1}
    diff = add(r, scale(-1, a))
    lhs = mul(r, add(one, mul(b, diff)))
    rhs = add(r, mul(b, mul(a, diff)))
    check(add(lhs, scale(-1, rhs)) == mul(b, mul(diff, diff)), 'support gap')
    p = mul(k, mul(t, r))
    y = add(h, scale(-1, p))
    check(mul(y, y) == add(add(mul(h, h), mul(p, p)),
                           scale(-2, mul(h, p))), 'square')
    poly = add(mul(z, z), add(scale(4, z), scale(5, one)))
    check(add(poly, scale(-1, partial(poly, 6))) == mul(add(one, z), add(one, z)),
          'exponential primitive')
    check(sum(c*(-1)**idx[6] for idx, c in poly.items()) == 2, 'endpoint')


def check_marginal(d, a):
    # Integrate against (1-r^2)^p without normalization, including both
    # possible locations of the hinge breakpoint relative to the sphere.
    p = (d-3)//2
    b = (d-3)*a/(1-a*a)
    lo = max(Q(-1), a-1/b)

    def moment(j, x):
        return sum((-1)**i*comb(p, i)*(1-x**(2*i+j+1))/(2*i+j+1)
                   for i in range(p+1))

    cap = moment(0, a)
    first = moment(1, a)
    hinge = ((1-b*a)**2*moment(0, lo) + 2*b*(1-b*a)*moment(1, lo)
             + b*b*moment(2, lo))
    f = (1-a*a)**p
    check(first == f*(1-a*a)/(d-1) and cap >= first > 0, 'cap integral')
    # e > 8/3 by the first four terms of its series.
    e_low = Q(8, 3)
    check(0 < hinge <= 2*e_low*f/b, 'hinge integral')
    check(hinge <= 2*e_low*(d-1)*cap/((d-3)*a), 'ratio')
    D = 2+1/(a*a)
    K = (d+2)/D
    check(2*K-K*K*D/(d+2) == K, 'moment reduction')
    check(a*d/(6*e_low*D) <= K*(d-3)*a/(2*e_low*(d-1)), 'linear bound')


def main():
    for d in range(4, 13):
        check_cone(d)
    print('PASS 9 symbolic Gram matrices, flat sides, divergence and flux')
    check_polynomials()
    print('PASS support gap, square, primitive and endpoint identities')
    count = 0
    for d in range(5, 66, 2):
        for a in [Q(1, 100), Q(1, 9), Q(1, 3), Q(1, 2), Q(3, 4), Q(99, 100)]:
            check_marginal(d, a)
            count += 1
    print(f'PASS {count} exact marginal and density checks')


if __name__ == '__main__':
    main()
