#!/usr/bin/env python3
"""Reproduce the finite and numerical checks for the Potts wire-cost note.

Run with Python 3.11 or later. Only the standard library is used.

Part 1 is exact integer arithmetic. It checks the shell counts in free boxes
by independent color and edge expansions. Part 2 checks finite pressure and
the critical supporting line. Part 3 compares two expansions of each proposed
infinite-volume width and tests their consequences. Decimal comparisons are
numerical checks, not proofs of infinite identities, thermodynamic limits,
tensor lower bounds, or algebraic independence.
"""

from decimal import Decimal as D, localcontext
from itertools import product
from math import comb

PARAMETERS = (3, 7, 47)
PRECISION = 145
TOL = D("1e-105")


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def close(label, left, right):
    gap = abs(left - right)
    require(gap < TOL, f"{label} missed tolerance, absolute residual {gap}")
    return gap


def edges(L):
    """Each horizontal or vertical bond appears once. No wraparound."""
    pairs = []
    for i in range(L * L):
        if i % L != L - 1:
            pairs.append((i, i + 1))
        if i + L < L * L:
            pairs.append((i, i + L))
    require(len(pairs) == len(set(pairs)) == 2 * L * (L - 1), "Bond count")
    return pairs


def match_count(colors, bonds):
    return sum(colors[i] == colors[j] for i, j in bonds)


def color_shells(L, q):
    bonds = edges(L)
    counts = [0] * (len(bonds) + 1)
    for colors in product(range(q), repeat=L * L):
        counts[match_count(colors, bonds)] += 1
    return counts


def partition_shells(L, q):
    """Enumerate unlabelled set partitions, weighting k classes by (q)_k.

    At each step a site joins one of k classes, or creates the next class.
    This avoids enumerating all q**9 colorings of a 3 by 3 box.
    """
    bonds = edges(L)
    counts = [0] * (len(bonds) + 1)
    labels = [0] * (L * L)

    def visit(i, classes, weight):
        if i == len(labels):
            counts[match_count(labels, bonds)] += weight
            return
        for color in range(classes):
            labels[i] = color
            visit(i + 1, classes, weight)
        if classes < q:
            labels[i] = classes
            visit(i + 1, classes + 1, weight * (q - classes))

    visit(0, 0, 1)
    return counts


def fk_coefficients(L, q):
    """Fortuin-Kasteleyn coefficients of Z(x) in powers of x-1.

    An edge subset F contributes q**components(F) * (x-1)**len(F),
    with isolated vertices included in components(F).
    """
    bonds = edges(L)
    coefficients = [0] * (len(bonds) + 1)
    for mask in range(1 << len(bonds)):
        labels = list(range(L * L))
        for j, (v, w) in enumerate(bonds):
            if mask >> j & 1:
                old, new = labels[v], labels[w]
                labels = [new if k == old else k for k in labels]
        coefficients[mask.bit_count()] += q ** len(set(labels))
    return coefficients


def fk_shells(coefficients):
    # Convert the FK polynomial from (x-1)^j to the monomial basis.
    return [sum((-1) ** (j - m) * comb(j, m) * coefficients[j]
                for j in range(m, len(coefficients)))
            for m in range(len(coefficients))]


def evaluate(coefficients, x):
    return sum(c * x ** j for j, c in enumerate(coefficients))


def exact_boxes():
    print("Exact finite boxes with free boundary")
    cases = []
    for L in (2, 3):
        for a in PARAMETERS:
            q, d = a * a, 2 * (a + 1)
            fk = fk_coefficients(L, q)
            A = fk_shells(fk)
            key = f"L={L}, q={q}"
            require(A == partition_shells(L, q), f"Color partitions vs FK, {key}")
            if L == 2 and q == 9:
                require(A == color_shells(L, q), "All 9^4 colorings vs FK")
            require(sum(A) == q ** (L * L) and A[-1] == q, f"Shell totals, {key}")
            require(all(v >= 0 for v in A), f"Nonnegative counts, {key}")
            Zb = evaluate(A, d)
            Zc = evaluate(A, a + 1)
            for x in (1, a + 1, d):
                require(evaluate(A, x) == evaluate(fk, x - 1), f"Partition sum, {key}")
            # If b is integral, the critical shell-support identity can be
            # checked without taking logs. Its exponential form is
            # 2^(N c_m) (A_m d^m)^t = (A_m (a+1)^m)^b, with t=b-2.
            b = d.bit_length() - 1
            if d == 2 ** b:
                for m, count in enumerate(A):
                    left = count ** 2 * d ** m * (count * d ** m) ** (b - 2)
                    right = (count * (a + 1) ** m) ** b
                    require(left == right, f"Exact support at m={m}, {key}")
            cases.append((L, a, A))
            print(f"  {key}   Z(critical)={Zc}   Z(b)={Zb}")
            if q == 9:
                print(f"    A[0..{len(A)-1}] = {A}")
    return cases


def log2(x):
    return D(x).ln() / D(2).ln()


def support_check(L, a, A):
    """Use the full finite Gibbs law to attain the critical support.

    With s_m=log2(A_m)/N and e_m=m/N, define r_m=p(b)-s_m-b e_m.
    The exact slack for a single shell is -b log2(probability_m at u)/N.
    The finite pressure is smooth. This tests a contact point, not a jump.
    """
    N, d = L * L, 2 * (a + 1)
    b = log2(d)
    t = b - 2
    u = b * (1 + t) / (2 + t)
    close("Critical tilt", u, log2(a + 1))
    Zb, Zc = evaluate(A, d), evaluate(A, a + 1)
    pb, pc = log2(Zb) / N, log2(Zc) / N
    support = b * pc - t * pb
    entropy, energy = D(0), D(0)
    for m, count in enumerate(A):
        if not count:
            continue
        crit = (a + 1) ** m
        mu = D(count * crit) / Zc
        entropy -= mu * log2(D(crit) / Zc) / N
        energy += mu * m / N
        # Shell cost is log2(count^2 d^m). Shell mass is count d^m.
        cost = log2(count ** 2 * d ** m) / N
        rate = -log2(D(count * d ** m) / Zb) / N
        slack = support - (cost - t * rate)
        require(slack >= 0, "A shell exceeded the supporting line")
        close("Shell slack", slack, -b * log2(mu) / N)
    rate = pb - entropy - b * energy
    cost = 2 * entropy + b * energy
    require(rate > 0, "Critical rate must be positive")
    close("Gibbs slope", rate, pb - pc - energy)
    close("Gibbs support", cost - t * rate, support)
    print(f"  L={L}, q={a*a}   R*={rate:.15f}   C*={cost:.15f}")


def product_width(a, terms):
    """Use exp(-lambda)=2/(a+sqrt(a^2-4)) to evaluate tanh(j lambda)."""
    x = D(a)
    z = (2 / (x + (x * x - 4).sqrt())) ** 2
    power, value = z, D(1)
    for _ in range(terms):
        value *= ((1 - power) / (1 + power)) ** 2
        power *= z
    return 2 * (x + 1) / x * ((x - 2) / (x + 2)).sqrt() * value


def theta_width(a, terms):
    """Jacobi theta_4(0,z) via its alternating series, with a separate nome."""
    x = D(a)
    z = ((x - (x * x - 4).sqrt()) / 2) ** 2
    theta = 1 + 2 * sum((-1) ** j * z ** (j * j) for j in range(1, terms + 1))
    return (2 + 2 / x) * (x - 2).sqrt() / (x + 2).sqrt() * theta ** 2


def lucas_width(terms):
    """Compute the Lucas product as one rational number before rounding."""
    L0, L1 = 2, 1
    numerator, denominator = 1, 1
    for _ in range(terms):
        L0, L1 = L0 + L1, L0 + 2 * L1
        numerator *= L0 * L0 - 4
        denominator *= L0 * L0
    return D(numerator) / D(denominator) * 8 / (3 * D(5).sqrt())


def agm(x, y):
    for _ in range(30):
        if abs(x - y) < TOL / 100:
            return (x + y) / 2
        x, y = (x + y) / 2, (x * y).sqrt()
    raise ArithmeticError("AGM did not converge")


def width_checks():
    # For a >= 3 the nome z is below 1/6. Before decimal rounding, the
    # omitted product changes the value by at most 4 sum_{j>n} z^j, since
    # 1 - tanh(j lambda)^2 <= 4 z^j. The alternating theta tail is smaller
    # than twice the next power. The Lucas product uses the same z at a=3.
    n, k = 180, 14
    product_tail = D(4) / (5 * 6 ** n)
    theta_tail = D(2) / 6 ** ((k + 1) ** 2)
    require(max(product_tail, theta_tail) < TOL / 1000, "Truncation too large")
    print(f"\nInfinite-width numerical checks, {PRECISION} working digits")
    print(f"  Unscaled tail bounds   product < {product_tail*2:.2E}, theta < {theta_tail*2:.2E}")
    widths = []
    for a in PARAMETERS:
        w = product_width(a, n)
        gap = close("Product vs theta", w, theta_width(a, k))
        widths.append(w)
        print(f"  W_{a*a} = {w:.45f}   gap {gap:.2E}")
    X = widths[0] * 15 / 8
    Y = widths[1] * 21 / 16
    Z = widths[2] * 329 / 288
    tests = [
        ("2XZ^2 = Y(X^2+Y^2)", 2 * X * Z ** 2, Y * (X ** 2 + Y ** 2)),
        ("Lucas product for W_9", lucas_width(n), widths[0]),
        ("AGM(X,Y^2/X) = sqrt(5)", agm(X, Y * Y / X), D(5).sqrt()),
    ]
    for label, left, right in tests:
        gap = close(label, left, right)
        report = f"{gap:.2E}" if gap else "zero at working precision"
        print(f"  {label}   absolute residual {report}")


def main():
    with localcontext() as ctx:
        ctx.prec = PRECISION
        cases = exact_boxes()
        print("\nFinite critical support using the full Gibbs law")
        for case in cases:
            support_check(*case)
        width_checks()
        print(f"\nAll exact checks passed. All numerical residuals < {TOL}.")


if __name__ == "__main__":
    main()
