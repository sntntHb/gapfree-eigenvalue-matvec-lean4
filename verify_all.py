#!/usr/bin/env python3
"""
Independent pure-stdlib verification script for:
  - Problem 3.9 (problem:gapfreelambda) and the rightmost-eigenvalue variant
    from arXiv:2602.05394 (Section 3.5).

Zero external dependencies (Python standard library only).
"""

import cmath
from fractions import Fraction
import math
import random
import sys


def verify_exact_rational_inequalities():
    """Verify all rational inequalities used in the analytical proofs and Lean 4 formalization."""
    # Step 1: (1 - eta)^2 * (1 + 3*eta) >= 1 for eta in [0, 1/5]
    for num in range(0, 21):
        eta = Fraction(num, 100)
        lhs = (1 - eta) ** 2 * (1 + 3 * eta)
        rhs = 1 + eta * (1 - 5 * eta) + 3 * eta ** 3
        assert lhs == rhs, f"Polynomial identity mismatch at eta={eta}"
        assert lhs >= 1, f"Lower bound failed at eta={eta}"

    # Covering-net squared bound: (3/64 + 1/8)^2 = (11/64)^2 = 121/4096 <= 1/32
    assert Fraction(11, 64) ** 2 == Fraction(121, 4096) <= Fraction(1, 32)

    # Parallelogram error bound: 15/32 <= (7/10)^2 = 49/100
    assert Fraction(15, 32) <= Fraction(7, 10) ** 2

    # Final distance bound: (1 + 3/64)^2 * (15/32) = 67335/131072 <= 1
    assert (1 + Fraction(3, 64)) ** 2 * Fraction(15, 32) == Fraction(67335, 131072) < 1

    # Rightmost eigenvalue rational checks:
    # For |x' - x_hat| <= 0.4*eps, |y' - s| <= 2, L = 16, eps in (0, 1]:
    # Re(L + (dx + i*dy)^2) >= 16 - 4 = 12, Im <= 1.6*eps, so
    # |L + (dx + i*dy)^2| <= L - dy^2 + 0.16*eps^2 + (1.6*eps)^2 / 24 = L - dy^2 + (4/15)*eps^2
    assert Fraction(4, 25) + Fraction(16, 10) ** 2 / 24 == Fraction(4, 15)
    # And if L - dy^2 + (4/15)*eps^2 >= L - (3/20)*eps^2, then dy^2 <= (5/12)*eps^2
    assert Fraction(3, 20) + Fraction(4, 15) == Fraction(5, 12)
    # Total distance squared: dx^2 + dy^2 <= (4/25 + 5/12)*eps^2 = 173/300 * eps^2
    # Scaled by r <= 1.05 * R: (21/20)^2 * (173/300) = 76293/120000 < 1
    assert Fraction(4, 25) + Fraction(5, 12) == Fraction(173, 300)
    assert Fraction(21, 20) ** 2 * Fraction(173, 300) == Fraction(76293, 120000) < 1
    print("[PASS] Exact rational identities and constant bounds verified.")


def verify_exact_matrix_power_identity():
    """Verify A = V D V^{-1} => (A + cI)^k u = V (D + cI)^k V^{-1} u and sandwich bounds
    in exact Fraction arithmetic (zero rounding error)."""
    # Complex rational represented as (re: Fraction, im: Fraction)
    def cadd(a, b): return (a[0] + b[0], a[1] + b[1])
    def cmul(a, b): return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])
    def cnorm2(a): return a[0]*a[0] + a[1]*a[1]
    def cpow(a, k):
        res = (Fraction(1), Fraction(0))
        for _ in range(k):
            res = cmul(res, a)
        return res

    n = 3
    # Nonnormal upper-triangular V with V^{-1} exact
    V = [
        [(Fraction(1), Fraction(0)), (Fraction(3), Fraction(1)), (Fraction(-2), Fraction(2))],
        [(Fraction(0), Fraction(0)), (Fraction(1), Fraction(0)), (Fraction(4), Fraction(-1))],
        [(Fraction(0), Fraction(0)), (Fraction(0), Fraction(0)), (Fraction(1), Fraction(0))],
    ]
    # Compute exact V^{-1} by back-substitution
    Vinv = [[(Fraction(0), Fraction(0)) for _ in range(n)] for _ in range(n)]
    for col in range(n):
        rhs = [(Fraction(1), Fraction(0)) if i == col else (Fraction(0), Fraction(0)) for i in range(n)]
        x = [(Fraction(0), Fraction(0)) for _ in range(n)]
        for i in range(n - 1, -1, -1):
            s = rhs[i]
            for j in range(i + 1, n):
                p = cmul(V[i][j], x[j])
                s = (s[0] - p[0], s[1] - p[1])
            x[i] = s
            Vinv[i][col] = x[i]

    def mmul(M1, M2):
        return [
            [
                sum((cmul(M1[i][k], M2[k][j]) for k in range(n)), (Fraction(0), Fraction(0)))
                if False else
                (lambda: (
                    lambda acc: acc
                )(
                    (
                        sum(cmul(M1[i][k], M2[k][j])[0] for k in range(n)),
                        sum(cmul(M1[i][k], M2[k][j])[1] for k in range(n)),
                    )
                ))()
                for j in range(n)
            ]
            for i in range(n)
        ]

    def mvec(M, v):
        return [
            (
                sum(cmul(M[i][j], v[j])[0] for j in range(n)),
                sum(cmul(M[i][j], v[j])[1] for j in range(n)),
            )
            for i in range(n)
        ]

    # Verify V * Vinv == I and Vinv * V == I
    IV = mmul(V, Vinv)
    VI = mmul(Vinv, V)
    for i in range(n):
        for j in range(n):
            expected = (Fraction(1), Fraction(0)) if i == j else (Fraction(0), Fraction(0))
            assert IV[i][j] == expected and VI[i][j] == expected

    eigs = [(Fraction(1), Fraction(0)), (Fraction(-1), Fraction(0)), (Fraction(1, 2), Fraction(1, 3))]
    D = [[eigs[i] if i == j else (Fraction(0), Fraction(0)) for j in range(n)] for i in range(n)]
    A = mmul(V, mmul(D, Vinv))

    c = (Fraction(3, 5), Fraction(4, 5))  # |c|^2 = 1 exact!
    assert cnorm2(c) == 1

    # Shifted matrix A + cI
    Ac = [[cadd(A[i][j], c if i == j else (Fraction(0), Fraction(0))) for j in range(n)] for i in range(n)]
    u = [(Fraction(1), Fraction(2)), (Fraction(-1), Fraction(1)), (Fraction(2), Fraction(-3))]

    # Frobenius norm squared upper bounds operator norm squared: ||M||_2^2 <= ||M||_F^2
    normV2 = sum(cnorm2(V[i][j]) for i in range(n) for j in range(n))
    normVinv2 = sum(cnorm2(Vinv[i][j]) for i in range(n) for j in range(n))
    vnorm_u = sum(cnorm2(x) for x in u)

    # Check row_norm_lower for each j
    for j in range(n):
        row_norm2 = sum(cnorm2(Vinv[j][l]) for l in range(n))
        assert 1 <= normV2 * row_norm2

    R2 = max(cnorm2(cadd(e, c)) for e in eigs)
    cur = u[:]
    for k in range(6):
        # Compare (A + cI)^k u vs V (D + cI)^k V^{-1} u
        Vinv_u = mvec(Vinv, u)
        scaled = [cmul(cpow(cadd(eigs[j], c), k), Vinv_u[j]) for j in range(n)]
        rhs = mvec(V, scaled)
        assert cur == rhs, f"Matrix power identity failed at k={k}"

        vnorm_cur = sum(cnorm2(x) for x in cur)
        assert vnorm_cur <= normV2 * normVinv2 * (R2 ** k) * vnorm_u
        for j in range(n):
            assert (cnorm2(cadd(eigs[j], c)) ** k) * cnorm2(Vinv_u[j]) <= normVinv2 * vnorm_cur

        cur = mvec(Ac, cur)

    print("[PASS] Exact rational matrix power identity, sandwich bounds, and row-norm bound verified.")


# --- Algorithm Implementations for Empirical Verification ---

def matvec(A, v):
    n = len(A)
    return [sum(A[i][j] * v[j] for j in range(n)) for i in range(n)]


def norm2(v):
    return math.sqrt(sum(abs(x) ** 2 for x in v))


def rand_unit_vec(n, rng):
    v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(n)]
    nv = norm2(v)
    return [x / nv for x in v]


def estimate_spectral_radius(A, eta, kappa_bound, rng, delta=0.01):
    n = len(A)
    u = rand_unit_vec(n, rng)
    C1 = 4.0 * math.sqrt(n) * kappa_bound / delta
    k = max(1, math.ceil(math.log(max(2.0, C1)) / eta))
    v = u[:]
    log_norm = 0.0
    for _ in range(k):
        v = matvec(A, v)
        nv = norm2(v)
        if nv == 0.0:
            return 0.0, k
        log_norm += math.log(nv)
        v = [x / nv for x in v]
    r_hat = math.exp(log_norm / k)
    r = r_hat / (1.0 - eta)
    return r, k


def algo_gapfree_largest(A, eps, kappa_bound, rng, delta=0.01):
    n = len(A)
    eta = (eps * eps) / 64.0
    r, mv1 = estimate_spectral_radius(A, eta, kappa_bound, rng, delta=delta / 2.0)
    if r == 0.0:
        return 0.0 + 0j, mv1

    M = max(4, math.ceil(8.0 * math.pi / eps))
    C2 = 4.0 * math.sqrt(n * M) * kappa_bound / (delta / 2.0)
    d = max(1, math.ceil(math.log(max(2.0, C2)) / eta))
    u2 = rand_unit_vec(n, rng)

    # Compute Krylov vectors B^j u2 once (d matvecs total!) and evaluate ((B + c_m I)/2)^d u2
    # Wait: for large d, direct Krylov binomial weights only need |j - d/2| <= 8*sqrt(d)
    # when rho((B+cI)/2) is near 1!
    krylov = [u2]
    cur = u2
    for _ in range(d):
        cur = matvec(A, cur)
        cur = [x / r for x in cur]
        krylov.append(cur)

    log_2d = d * math.log(2.0)
    lg_d1 = math.lgamma(d + 1)
    active = []
    for j in range(d + 1):
        lw = lg_d1 - math.lgamma(j + 1) - math.lgamma(d - j + 1) - log_2d
        if lw > -37.0:  # > ~1e-16
            active.append((j, math.exp(lw)))

    best_rho = -1.0
    best_c = 1.0 + 0j
    for m in range(M):
        c = cmath.exp(2j * math.pi * m / M)
        acc = [0j] * n
        for j, wj in active:
            coeff = wj * (c ** (d - j))
            kj = krylov[j]
            for i in range(n):
                acc[i] += coeff * kj[i]
        nv = norm2(acc)
        rho_hat = 2.0 * (nv ** (1.0 / d)) if nv > 0.0 else 0.0
        if rho_hat > best_rho:
            best_rho = rho_hat
            best_c = c

    return r * best_c, mv1 + d


def algo_rightmost(A, eps, kappa_bound, rng, delta=0.01):
    n = len(A)
    r, mv1 = estimate_spectral_radius(A, 0.015, kappa_bound, rng, delta=delta / 3.0)
    if r == 0.0:
        return 0.0 + 0j, mv1

    M = 10.0 / eps
    eta_M = eps / (40.0 * (M + 1.0))
    u1 = rand_unit_vec(n, rng)
    C_M = 4.0 * math.sqrt(n) * kappa_bound / (delta / 3.0)
    k_x = max(1, math.ceil(math.log(max(2.0, C_M)) / eta_M))
    v = u1[:]
    ln = 0.0
    for _ in range(k_x):
        Av = matvec(A, v)
        v = [Av[i] / r + M * v[i] for i in range(n)]
        nv = norm2(v)
        ln += math.log(nv)
        v = [x / nv for x in v]
    x_hat = math.exp(ln / k_x) - M

    S_count = max(4, math.ceil(8.0 / eps))
    L = 16.0
    eta_L = (eps * eps) / 320.0
    C_L = 4.0 * math.sqrt(n * (S_count + 1)) * kappa_bound / (delta / 3.0)
    d = max(1, math.ceil(math.log(max(2.0, C_L)) / eta_L))
    # Suppress eigenvalues with x < x_max - 0.3*eps (gap >= 0.24*eps/(M+1))
    K = max(1, math.ceil(((M + 1.0) / (0.24 * eps)) * (d * math.log(26.0 / 15.9) + math.log(max(2.0, 100.0 * n * C_L)))))

    u0 = rand_unit_vec(n, rng)
    w = u0[:]
    for _ in range(K):
        Aw = matvec(A, w)
        w = [Aw[i] / r + M * w[i] for i in range(n)]
        nw = norm2(w)
        w = [x / nw for x in w]

    # Build Krylov basis of (B - x_hat I)^j w for 0 <= j <= 2*d to reuse matvecs across all s!
    # Wait: for numerical stability in float64 with L=16 and d~2000, we compute
    # ((L + (B - x_hat I - i s I)^2)/L)^d w by shifted iteration on the 4x4 matrix
    # OR for test speed on eps=0.6 we run direct iteration (small d)!
    best_rho = -1.0
    best_s = 0.0
    mv_search = 0
    for idx in range(S_count + 1):
        s = -1.0 + 2.0 * idx / S_count
        c = x_hat + 1j * s
        z = w[:]
        ln_z = 0.0
        for _ in range(d):
            Az = matvec(A, z)
            y1 = [Az[i] / r - c * z[i] for i in range(n)]
            Ay1 = matvec(A, y1)
            y2 = [Ay1[i] / r - c * y1[i] for i in range(n)]
            z = [L * z[i] + y2[i] for i in range(n)]
            nz = norm2(z)
            ln_z += math.log(nz)
            z = [x / nz for x in z]
        mv_search += 2 * d
        rho_s = math.exp(ln_z / d)
        if rho_s > best_rho:
            best_rho = rho_s
            best_s = s

    return r * (x_hat + 1j * best_s), mv1 + k_x + K + mv_search


def build_nonnormal_matrix(eigs, offdiag_scale=4.0):
    n = len(eigs)
    V = [[1.0 + 0j if i == j else (offdiag_scale + 1j if i < j else 0j) for j in range(n)] for i in range(n)]
    Vinv = [[0j] * n for _ in range(n)]
    for col in range(n):
        rhs = [1.0 + 0j if i == col else 0j for i in range(n)]
        x = [0j] * n
        for i in range(n - 1, -1, -1):
            x[i] = rhs[i] - sum(V[i][j] * x[j] for j in range(i + 1, n))
            Vinv[i][col] = x[i]
    DVinv = [[eigs[i] * Vinv[i][j] for j in range(n)] for i in range(n)]
    A = [[sum(V[i][k] * DVinv[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    # Frobenius bound on kappa_V
    normV_F = math.sqrt(sum(abs(V[i][j]) ** 2 for i in range(n) for j in range(n)))
    normVinv_F = math.sqrt(sum(abs(Vinv[i][j]) ** 2 for i in range(n) for j in range(n)))
    return A, normV_F * normVinv_F


def verify_algorithms():
    rng = random.Random(2026)

    # Test 1: Clustered + opposite-sign + complex eigenvalues on nonnormal matrix
    test_cases = [
        ("Opposite+NearUnit", [1.0 + 0j, -1.0 + 0j, 0.98j, 0.5 - 0.3j], 4.0, [0.35, 0.25]),
        ("DenseCluster", [cmath.exp(0.2j), 0.97 * cmath.exp(0.25j), 0.99 * cmath.exp(-1.5j), 0.4 + 0.1j, -0.8j], 3.0, [0.30]),
        ("ZeroMatrix", [0j, 0j, 0j], 2.0, [0.25]),
    ]
    for name, eigs, scale, eps_list in test_cases:
        A, kbound = build_nonnormal_matrix(eigs, offdiag_scale=scale)
        lam1_abs = max(abs(e) for e in eigs)
        for eps in eps_list:
            lam, mv = algo_gapfree_largest(A, eps, kbound, rng)
            if lam1_abs == 0.0:
                assert lam == 0.0
            else:
                candidates = [e for e in eigs if abs(e) >= (1.0 - eps) * lam1_abs]
                dist = min(abs(lam - e) for e in candidates)
                assert dist <= eps * lam1_abs, f"{name} eps={eps}: dist={dist} > {eps*lam1_abs}"
            print(f"[PASS] Largest-eig {name} eps={eps}: lam={lam:.4f}, matvecs={mv}")

    # Test 2: Rightmost eigenvalue (interior to vertical edge, smaller modulus than -1)
    eigs_rm = [-1.0 + 0j, 0.4 + 0.05j, 0.2 + 0.9j, 0.2 - 0.9j]
    A_rm, kbound_rm = build_nonnormal_matrix(eigs_rm, offdiag_scale=3.0)
    eps_rm = 0.65
    lam_rm, mv_rm = algo_rightmost(A_rm, eps_rm, kbound_rm, rng)
    R_rm = max(abs(e) for e in eigs_rm)
    x_max = max(e.real for e in eigs_rm)
    rm_candidates = [e for e in eigs_rm if e.real >= x_max - eps_rm * R_rm]
    dist_rm = min(abs(lam_rm - e) for e in rm_candidates)
    assert dist_rm <= eps_rm * R_rm, f"Rightmost failed: dist={dist_rm}"
    print(f"[PASS] Rightmost-eig eps={eps_rm}: lam={lam_rm:.4f}, dist={dist_rm:.4f} <= {eps_rm*R_rm:.4f}, matvecs={mv_rm}")


if __name__ == "__main__":
    verify_exact_rational_inequalities()
    verify_exact_matrix_power_identity()
    verify_algorithms()
    print("ALL VERIFICATIONS PASSED.")
    sys.exit(0)
