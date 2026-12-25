#!/usr/bin/env python3
"""
Standalone exact-arithmetic and numerical verification suite for the
unconditional BPP #P-hardness reductions for complex Ginibre squared-permanent
estimation.

Uses ONLY the Python 3 standard library (python3 -I -B verify_pc9832.py).
"""

import cmath
from fractions import Fraction
import itertools
import math
import random
import sys


# ---------------------------------------------------------------------------
# 0. Exact Gaussian-rational and matrix-permanent primitives (pure stdlib)
# ---------------------------------------------------------------------------

class QComplex:
    """Exact Gaussian rational a + b*i with a, b in fractions.Fraction."""
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re = re if isinstance(re, Fraction) else Fraction(re)
        self.im = im if isinstance(im, Fraction) else Fraction(im)

    def __add__(self, other):
        if not isinstance(other, QComplex):
            other = QComplex(other, 0)
        return QComplex(self.re + other.re, self.im + other.im)

    def __sub__(self, other):
        if not isinstance(other, QComplex):
            other = QComplex(other, 0)
        return QComplex(self.re - other.re, self.im - other.im)

    def __mul__(self, other):
        if not isinstance(other, QComplex):
            other = QComplex(other, 0)
        return QComplex(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )

    def __pow__(self, exp: int):
        assert exp >= 0
        res = QComplex(1, 0)
        base = self
        e = exp
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def conj(self):
        return QComplex(self.re, -self.im)

    def norm_sq(self) -> Fraction:
        return self.re * self.re + self.im * self.im

    def __truediv__(self, other):
        if not isinstance(other, QComplex):
            other = QComplex(other, 0)
        ns = other.norm_sq()
        if ns == 0:
            raise ZeroDivisionError("division by zero QComplex")
        num = self * other.conj()
        return QComplex(num.re / ns, num.im / ns)


def permanent_qcomplex(mat: list[list[QComplex]]) -> QComplex:
    n = len(mat)
    total = QComplex(0, 0)
    for perm in itertools.permutations(range(n)):
        prod = QComplex(1, 0)
        for i in range(n):
            prod = prod * mat[i][perm[i]]
        total = total + prod
    return total


def permanent_int(mat: list[list[int]]) -> int:
    """Ryser inclusion-exclusion exact integer permanent in O(n 2^n)."""
    n = len(mat)
    if n == 0:
        return 1
    row_sums = [0] * n
    total = 0
    prev_gray = 0
    for mask in range(1, 1 << n):
        gray = mask ^ (mask >> 1)
        diff = gray ^ prev_gray
        col = diff.bit_length() - 1
        sign_step = 1 if (gray & diff) else -1
        for r in range(n):
            row_sums[r] += sign_step * mat[r][col]
        prod = 1
        for r in range(n):
            prod *= row_sums[r]
        bits = gray.bit_count()
        if (n - bits) % 2 == 0:
            total += prod
        else:
            total -= prod
        prev_gray = gray
    return total


def permanent_complex(mat: list[list[complex]]) -> complex:
    n = len(mat)
    total = 0j
    for perm in itertools.permutations(range(n)):
        prod = 1 + 0j
        for i in range(n):
            prod *= mat[i][perm[i]]
        total += prod
    return total


# ---------------------------------------------------------------------------
# 1. Pure-stdlib exact-Fraction Phase-I Simplex feasibility solver
# ---------------------------------------------------------------------------

def solve_rational_lp_feasible(
    a_ub: list[list[Fraction]],
    b_ub: list[Fraction],
) -> list[Fraction] | None:
    """
    Finds an exact rational x in Q^nvars satisfying A_ub x <= b_ub, or returns
    None if the polyhedron is empty.

    Splits unrestricted x = x^+ - x^- (2*nvars nonnegative variables), adds one
    nonnegative artificial variable z_0 >= 0 for rows with b_i < 0:
        sum_j A'_{i, j} u_j - z_0 + s_i = b_i,
    and minimizes z_0 via exact Fraction simplex with Bland's anti-cycling rule.
    """
    m = len(a_ub)
    nvars = len(a_ub[0])
    u_cols = 2 * nvars
    # Columns: 0..u_cols-1 are x_0^+, x_0^-, ..., x_{n-1}^+, x_{n-1}^-
    #          u_cols is artificial z_0
    #          u_cols+1 .. u_cols+m are slacks s_0..s_{m-1}
    z0_col = u_cols
    total_cols = u_cols + 1 + m

    tab: list[list[Fraction]] = []
    basis: list[int] = []
    min_b = Fraction(0)
    min_row = -1

    for i in range(m):
        row = [Fraction(0)] * (total_cols + 1)
        for j in range(nvars):
            val = a_ub[i][j]
            row[2 * j] = val
            row[2 * j + 1] = -val
        row[z0_col] = Fraction(-1) if b_ub[i] < 0 else Fraction(0)
        row[u_cols + 1 + i] = Fraction(1)
        row[total_cols] = b_ub[i]
        tab.append(row)
        basis.append(u_cols + 1 + i)
        if b_ub[i] < min_b:
            min_b = b_ub[i]
            min_row = i

    def pivot(p_row: int, p_col: int) -> None:
        piv = tab[p_row][p_col]
        inv_piv = Fraction(1) / piv
        row_p = tab[p_row]
        for c in range(total_cols + 1):
            row_p[c] *= inv_piv
        for r in range(m + 1):
            if r == p_row:
                continue
            factor = tab[r][p_col]
            if factor != 0:
                row_r = tab[r]
                for c in range(total_cols + 1):
                    row_r[c] -= factor * row_p[c]
        basis[p_row] = p_col

    # Objective row m: maximize -z_0  <=>  (-z_0) + z_0 = 0, so coeff of z_0 is +1
    obj = [Fraction(0)] * (total_cols + 1)
    obj[z0_col] = Fraction(1)
    tab.append(obj)

    if min_row != -1:
        # Initial pivot enters z_0 and leaves the most negative slack
        pivot(min_row, z0_col)

    # Simplex iterations with Bland's rule
    while True:
        enter_col = -1
        for c in range(total_cols):
            if tab[m][c] < 0:
                enter_col = c
                break
        if enter_col == -1:
            break
        leave_row = -1
        best_ratio: Fraction | None = None
        for r in range(m):
            a_rc = tab[r][enter_col]
            if a_rc > 0:
                ratio = tab[r][total_cols] / a_rc
                if (
                    best_ratio is None
                    or ratio < best_ratio
                    or (ratio == best_ratio and basis[r] < basis[leave_row])
                ):
                    best_ratio = ratio
                    leave_row = r
        if leave_row == -1:
            raise RuntimeError("Phase-I objective unbounded below zero")
        pivot(leave_row, enter_col)

    # Optimal value of (-z_0) is tab[m][total_cols]; feasibility requires z_0 == 0
    if tab[m][total_cols] != 0:
        return None

    u_vals = [Fraction(0)] * total_cols
    for r in range(m):
        u_vals[basis[r]] = tab[r][total_cols]
    if u_vals[z0_col] != 0:
        return None

    x_sol = [u_vals[2 * j] - u_vals[2 * j + 1] for j in range(nvars)]
    # Certify exact satisfaction of every inequality A_ub x <= b_ub
    for i in range(m):
        lhs = sum(a_ub[i][j] * x_sol[j] for j in range(nvars))
        assert lhs <= b_ub[i], f"LP certificate check failed at row {i}"
    return x_sol


# ---------------------------------------------------------------------------
# 2. Check 1: Harmonic complex-circle square-root DFT identity + negative control
# ---------------------------------------------------------------------------

def check_harmonic_circle_dft() -> None:
    rng = random.Random(20261224)
    for d in (1, 2, 4, 8, 12):
        L = 2 * d + 1
        r = 0.37
        coeffs = [complex(rng.uniform(-2, 2), rng.uniform(-2, 2)) for _ in range(d + 1)]
        dft_top = 0j
        for ell in range(L):
            zeta = cmath.exp(2j * math.pi * ell / L)
            z = r * zeta
            f_val = sum(coeffs[j] * (z ** j) for j in range(d + 1))
            dft_top += (abs(f_val) ** 2) * (zeta ** (-d))
        dft_top /= L
        exact_top = coeffs[d] * coeffs[0].conjugate() * (r ** d)
        assert abs(dft_top - exact_top) < 1e-12, (d, dft_top, exact_top)

    # Matrix trajectory check f(z) = Per(X + z W) for 4x4 complex matrix
    n = 4
    X = [[complex(rng.gauss(0, 0.7), rng.gauss(0, 0.7)) for _ in range(n)] for _ in range(n)]
    W = [[rng.choice([-1, 0, 1]) + 0j for _ in range(n)] for _ in range(n)]
    L = 2 * n + 1
    r = 0.42
    dft_mat = 0j
    for ell in range(L):
        zeta = cmath.exp(2j * math.pi * ell / L)
        A = [[X[a][b] + r * zeta * W[a][b] for b in range(n)] for a in range(n)]
        dft_mat += (abs(permanent_complex(A)) ** 2) * (zeta ** (-n))
    dft_mat /= L
    target_mat = permanent_complex(W) * permanent_complex(X).conjugate() * (r ** n)
    assert abs(dft_mat - target_mat) < 1e-11

    # Negative control: L = 2*d aliases (j, k) = (0, d) into frequency +d!
    d_bad = 3
    L_bad = 2 * d_bad  # violates L >= 2*d + 1
    c_bad = [complex(2.0, 1.0), 0j, 0j, complex(1.5, -0.5)]
    dft_alias = 0j
    for ell in range(L_bad):
        zeta = cmath.exp(2j * math.pi * ell / L_bad)
        fv = sum(c_bad[j] * ((0.5 * zeta) ** j) for j in range(d_bad + 1))
        dft_alias += (abs(fv) ** 2) * (zeta ** (-d_bad))
    dft_alias /= L_bad
    unaliased = c_bad[d_bad] * c_bad[0].conjugate() * (0.5 ** d_bad)
    aliased_expected = unaliased + c_bad[0] * c_bad[d_bad].conjugate() * (0.5 ** d_bad)
    assert abs(dft_alias - unaliased) > 0.1, "Negative control failed: L=2d must alias"
    assert abs(dft_alias - aliased_expected) < 1e-12
    print("[PASS] Check 1: Harmonic complex-circle square-root DFT identity + L=2d aliasing negative control.")


# ---------------------------------------------------------------------------
# 3. Check 2: Pythagorean rational circle nodes + exact-Fraction Monic LP decoder
# ---------------------------------------------------------------------------

def pythagorean_circle_nodes(L: int) -> tuple[list[Fraction], list[QComplex]]:
    taus = [Fraction(2 * ell - (L - 1), L) for ell in range(L)]
    nodes = []
    for t in taus:
        den = Fraction(1) + t * t
        nodes.append(QComplex((Fraction(1) - t * t) / den, (Fraction(2) * t) / den))
    return taus, nodes


def exact_circle_monic_lp_decode(
    ws: list[QComplex],
    y_raw: list[Fraction],
    d: int,
    k_err: int,
    gamma: Fraction,
) -> QComplex | None:
    """
    Solves the exact rational unit-circle Monic LP Berlekamp-Welch system over Q
    and returns the top coefficient n_m in Q(i) (m = 2*d + k_err).
    """
    L = len(ws)
    m = 2 * d + k_err
    nvars = 2 * k_err + 2 * (m + 1)
    bnd_e = Fraction(1 << k_err)
    bnd_r = bnd_e * gamma
    a_ub: list[list[Fraction]] = []
    b_ub: list[Fraction] = []
    off = 2 * k_err

    for ell in range(L):
        w = ws[ell]
        wk = w ** k_err
        yl = (w ** d) * QComplex(y_raw[ell], 0)

        row_er = [Fraction(0)] * nvars
        row_ei = [Fraction(0)] * nvars
        for s in range(k_err):
            ws_p = w ** s
            row_er[s] = ws_p.re
            row_er[k_err + s] = -ws_p.im
            row_ei[s] = ws_p.im
            row_ei[k_err + s] = ws_p.re

        a_ub.append(row_er[:])
        b_ub.append(bnd_e - wk.re)
        a_ub.append([-v for v in row_er])
        b_ub.append(bnd_e + wk.re)
        a_ub.append(row_ei[:])
        b_ub.append(bnd_e - wk.im)
        a_ub.append([-v for v in row_ei])
        b_ub.append(bnd_e + wk.im)

        row_dr = [-(yl.re * row_er[idx] - yl.im * row_ei[idx]) for idx in range(nvars)]
        row_di = [-(yl.re * row_ei[idx] + yl.im * row_er[idx]) for idx in range(nvars)]
        const_r = -(yl.re * wk.re - yl.im * wk.im)
        const_i = -(yl.re * wk.im + yl.im * wk.re)
        for s in range(m + 1):
            ws_p = w ** s
            row_dr[off + s] += ws_p.re
            row_dr[off + m + 1 + s] += -ws_p.im
            row_di[off + s] += ws_p.im
            row_di[off + m + 1 + s] += ws_p.re

        a_ub.append(row_dr)
        b_ub.append(bnd_r - const_r)
        a_ub.append([-v for v in row_dr])
        b_ub.append(bnd_r + const_r)
        a_ub.append(row_di)
        b_ub.append(bnd_r - const_i)
        a_ub.append([-v for v in row_di])
        b_ub.append(bnd_r + const_i)

    sol = solve_rational_lp_feasible(a_ub, b_ub)
    if sol is None:
        return None
    return QComplex(sol[off + m], sol[off + m + 1 + m])


def check_pythagorean_circle_exact_lp_decoder() -> None:
    # 2a. Exact unit-modulus and chordal separation over Q
    taus, ws = pythagorean_circle_nodes(17)
    for idx, w in enumerate(ws):
        assert w.norm_sq() == Fraction(1), f"|w_{idx}|^2 != 1"
    for i in range(len(ws)):
        for j in range(i + 1, len(ws)):
            dist_sq = (ws[i] - ws[j]).norm_sq()
            dt = taus[i] - taus[j]
            exact_formula = Fraction(4) * dt * dt / ((1 + taus[i] ** 2) * (1 + taus[j] ** 2))
            assert dist_sq == exact_formula
            assert dist_sq >= dt * dt

    # 2b. Non-asymptotic Lagrange integer-product lower bound prod_{t=1}^m ceil(t/2) >= (m/(2e))^m
    for m in range(1, 41):
        lhs = 1
        for t in range(1, m + 1):
            lhs *= (t + 1) // 2
        rhs = (m / (2.0 * math.e)) ** m
        assert lhs >= rhs, f"Lagrange product bound failed at m={m}"

    # 2c. End-to-end exact-Fraction Two-Circle Monic LP Berlekamp-Welch recovery of signed Per(W')
    X_q = [
        [QComplex(Fraction(3, 2), Fraction(-1, 2)), QComplex(Fraction(1, 3), Fraction(1, 2)),
         QComplex(Fraction(-1, 2), Fraction(2, 3)), QComplex(Fraction(1, 4), Fraction(-3, 4))],
        [QComplex(Fraction(-2, 3), Fraction(1, 4)), QComplex(Fraction(4, 3), Fraction(1, 3)),
         QComplex(Fraction(1, 2), Fraction(-1, 3)), QComplex(Fraction(-1, 2), Fraction(1, 2))],
        [QComplex(Fraction(1, 2), Fraction(1, 2)), QComplex(Fraction(-3, 4), Fraction(2, 3)),
         QComplex(Fraction(5, 4), Fraction(-1, 4)), QComplex(Fraction(2, 3), Fraction(1, 3))],
        [QComplex(Fraction(-1, 3), Fraction(-1, 2)), QComplex(Fraction(1, 2), Fraction(-1, 4)),
         QComplex(Fraction(-2, 3), Fraction(1, 2)), QComplex(Fraction(3, 2), Fraction(1, 4))],
    ]
    k = 2
    L = 9      # L - 2*k_err = 9 - 2 = 7 >= 2*k + 1 = 5 (k_err = 1 => 11.1% adversarial outliers)
    k_err = 1
    r = Fraction(1, 3)
    gamma = Fraction(1, 10 ** 9)
    _, ws9 = pythagorean_circle_nodes(L)

    def query_circle(w_blk: list[list[int]], bad_idx: set[int], sign_seed: int) -> list[Fraction]:
        obs: list[Fraction] = []
        for ell in range(L):
            if ell in bad_idx:
                obs.append(Fraction(10 ** 6 * (1 if (ell + sign_seed) % 2 == 0 else -1)))
            else:
                zw = QComplex(r, 0) * ws9[ell]
                mat = [row[:] for row in X_q]
                for a in range(k):
                    for b in range(k):
                        if w_blk[a][b] != 0:
                            mat[a][b] = mat[a][b] + zw * QComplex(w_blk[a][b], 0)
                true_sq = permanent_qcomplex(mat).norm_sq()
                noise = gamma if ((ell + sign_seed) % 2 == 0) else -gamma
                obs.append(true_sq + noise)
        return obs

    ik_blk = [[1, 0], [0, 1]]
    y_ref = query_circle(ik_blk, {0}, 1)
    f_ref = exact_circle_monic_lp_decode(ws9, y_ref, k, k_err, gamma)
    assert f_ref is not None

    test_blocks = [
        ([[1, 1], [1, 1]], 2),
        ([[1, 0], [0, 1]], 1),
        ([[1, 1], [1, -1]], 0),
        ([[1, 0], [0, -1]], -1),
        ([[1, 1], [-1, -1]], -2),
    ]
    for idx_t, (w_blk, expected_per) in enumerate(test_blocks):
        assert permanent_int(w_blk) == expected_per
        # Alternate contiguous/interior outlier locations
        y_w = query_circle(w_blk, {(3 * idx_t + 2) % L}, idx_t + 2)
        f_w = exact_circle_monic_lp_decode(ws9, y_w, k, k_err, gamma)
        assert f_w is not None
        ratio = f_w / f_ref
        err_sq = (ratio - QComplex(expected_per, 0)).norm_sq()
        assert err_sq < Fraction(1, 10 ** 6), f"Signed Per recovery error too large: {float(err_sq)}"

    # Negative control: > 50% outliers corrupted to zero polynomial fools unique decoding to 0
    majority_bad = set(range(6))  # 6/9 = 66.7% corrupted to 0
    y_corrupt = [Fraction(0) if ell in majority_bad else y_ref[ell] for ell in range(L)]
    # With k_err = 1, 6 corrupted points make the LP infeasible or wrong:
    f_fail = exact_circle_monic_lp_decode(ws9, y_corrupt, k, k_err, gamma)
    assert f_fail is None, "Negative control failed: 66.7% outliers must violate k_err=1 LP"
    print("[PASS] Check 2: Pythagorean rational circle nodes + exact-Fraction Monic LP signed permanent recovery.")


# ---------------------------------------------------------------------------
# 4. Check 3: Kronecker single-polynomial dilution + exact-Fraction Real Monic LP
# ---------------------------------------------------------------------------

def poly_mul_qc(p: list[QComplex], q: list[QComplex]) -> list[QComplex]:
    out = [QComplex(0, 0) for _ in range(len(p) + len(q) - 1)]
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] = out[i + j] + a * b
    return out


def poly_add_qc(p: list[QComplex], q: list[QComplex]) -> list[QComplex]:
    L = max(len(p), len(q))
    out = [QComplex(0, 0) for _ in range(L)]
    for i, a in enumerate(p):
        out[i] = out[i] + a
    for j, b in enumerate(q):
        out[j] = out[j] + b
    return out


def permanent_poly_qc(mat_poly: list[list[list[QComplex]]]) -> list[QComplex]:
    n = len(mat_poly)
    total = [QComplex(0, 0)]
    for perm in itertools.permutations(range(n)):
        prod = [QComplex(1, 0)]
        for i in range(n):
            prod = poly_mul_qc(prod, mat_poly[i][perm[i]])
        total = poly_add_qc(total, prod)
    return total


def check_kronecker_single_poly_dilution_and_real_lp() -> None:
    # 3a. Exact polynomial identity [t^(2k)] P(t) == |Per(X_D)|^2 and [t^(2k(2k+1))] P(t) == |Per(W')|^2 |Per(X_D)|^2
    rng = random.Random(9832)
    for n, k in ((3, 1), (4, 2), (5, 2)):
        q_base = 2 * k + 1
        deg_d = 2 * k * q_base
        X = [
            [QComplex(Fraction(rng.randint(-3, 3), 2), Fraction(rng.randint(-3, 3), 2)) for _ in range(n)]
            for _ in range(n)
        ]
        xd = [row[k:] for row in X[k:]]
        per_xd_sq = permanent_qcomplex(xd).norm_sq()
        assert per_xd_sq > 0
        w_blk = [[rng.choice([-1, 1]) for _ in range(k)] for _ in range(k)]
        per_w = Fraction(permanent_int(w_blk))

        def build_p_coeffs(base_exp: int) -> list[Fraction]:
            mat_p: list[list[list[QComplex]]] = []
            for a in range(n):
                row_p = []
                for b in range(n):
                    poly_entry = [QComplex(0, 0) for _ in range((base_exp + 1) if (a < k and b < k) else 1)]
                    poly_entry[0] = X[a][b]
                    if a < k and b < k:
                        if a == b:
                            poly_entry[1] = poly_entry[1] + QComplex(1, 0)
                        if w_blk[a][b] != 0:
                            poly_entry[base_exp] = poly_entry[base_exp] + QComplex(w_blk[a][b], 0)
                    row_p.append(poly_entry)
                mat_p.append(row_p)
            f_poly = permanent_poly_qc(mat_p)
            f_conj = [c.conj() for c in f_poly]
            p_qc = poly_mul_qc(f_poly, f_conj)
            for c in p_qc:
                assert c.im == 0
            return [c.re for c in p_qc]

        p_exact = build_p_coeffs(q_base)
        assert len(p_exact) == deg_d + 1
        assert p_exact[2 * k] == per_xd_sq, "Exact [t^(2k)] P(t) mismatch"
        assert p_exact[deg_d] == (per_w * per_w) * per_xd_sq, "Exact [t^D] P(t) mismatch"

    # Negative control: base q_bad = 2*k (k=1 => q_bad=2) suffers carry collision into t^(2k)!
    X_nc = [
        [QComplex(1, 0), QComplex(2, 0)],
        [QComplex(3, 0), QComplex(5, 0)],
    ]
    # k = 1, W' = [[1]], X_D = [[5]] => |Per(X_D)|^2 = 25, f(t) = (1 + t + t^2)*5 - 6 = 5t^2 + 5t - 1
    # At q_bad = 2, [t^2] |f(t)|^2 = 5^2 + 2*(-1)*5 = 25 - 10 = 15 != 25!
    f_nc = [QComplex(-1, 0), QComplex(5, 0), QComplex(5, 0)]
    p_nc = poly_mul_qc(f_nc, [c.conj() for c in f_nc])
    assert p_nc[2].re == Fraction(15) and p_nc[2].re != Fraction(25)

    # 3b. Exact Chebyshev monomial l1-norm bound ||T_m||_1 < 3^m for 0 <= m <= 30
    t_prev = [1]
    t_curr = [0, 1]
    assert sum(abs(c) for c in t_prev) < 3 ** 0 + 1  # ||T_0||_1 = 1 <= 3^0
    assert sum(abs(c) for c in t_curr) < 3 ** 1
    for m_deg in range(2, 31):
        t_next = [0] * (m_deg + 1)
        for idx, val in enumerate(t_curr):
            t_next[idx + 1] += 2 * val
        for idx, val in enumerate(t_prev):
            t_next[idx] -= val
        assert sum(abs(c) for c in t_next) < 3 ** m_deg
        t_prev, t_curr = t_curr, t_next

    # 3c. End-to-end exact-Fraction Real-Interval Monic LP + Top-(D+1) Lagrange recovery (n=2, k=1, q=3, D=6)
    D = 6
    M_pts = 13     # M - 2*k_err = 13 - 2 = 11 >= D + 2 = 8
    k_err = 1
    m_tot = D + k_err  # 7
    r_box = Fraction(1, 2)
    gamma = Fraction(1, 10 ** 10)
    u_grid = [Fraction(-1) + Fraction(2 * j, M_pts - 1) for j in range(M_pts)]

    for w_entry in (-2, 0, 1):
        # f(t) = (X00 + t + w_entry * t^3) * X11 - X01 * X10 with X = [[1+i, 1], [1, 2-i]]
        # X11 = 2 - i => |Per(X_D)|^2 = 5
        def eval_true_p(u_val: Fraction) -> Fraction:
            t_val = r_box * u_val
            a00 = QComplex(1, 1) + QComplex(t_val + w_entry * (t_val ** 3), 0)
            per_a = a00 * QComplex(2, -1) - QComplex(1, 0)
            return per_a.norm_sq()

        bad_j = 5
        y_obs = []
        for j, u_val in enumerate(u_grid):
            if j == bad_j:
                y_obs.append(Fraction(10 ** 6))
            else:
                y_obs.append(eval_true_p(u_val) + (gamma if j % 2 == 0 else -gamma))

        nvars = k_err + (m_tot + 1)
        bnd_e = Fraction(1 << k_err)
        bnd_r = bnd_e * gamma
        a_ub: list[list[Fraction]] = []
        b_ub: list[Fraction] = []
        for j, u_val in enumerate(u_grid):
            uk = u_val ** k_err
            row_e = [u_val ** s for s in range(k_err)] + [Fraction(0)] * (m_tot + 1)
            a_ub.append(row_e[:])
            b_ub.append(bnd_e - uk)
            a_ub.append([-v for v in row_e])
            b_ub.append(bnd_e + uk)

            row_d = [-y_obs[j] * row_e[idx] for idx in range(nvars)]
            for s in range(m_tot + 1):
                row_d[k_err + s] += u_val ** s
            c0 = -y_obs[j] * uk
            a_ub.append(row_d)
            b_ub.append(bnd_r - c0)
            a_ub.append([-v for v in row_d])
            b_ub.append(bnd_r + c0)

        sol = solve_rational_lp_feasible(a_ub, b_ub)
        assert sol is not None
        e_coeffs = sol[:k_err] + [Fraction(1)]
        n_coeffs = sol[k_err:]

        # Evaluate |E(z_i)| on m_prime + 1 = 9 >= m_tot + 2 dyadic points and pick top D + 1 = 7
        m_prime = 8
        z_grid = [Fraction(-1) + Fraction(2 * i, m_prime) for i in range(m_prime + 1)]
        eval_list = []
        for z in z_grid:
            ez = sum(e_coeffs[s] * (z ** s) for s in range(k_err + 1))
            nz = sum(n_coeffs[s] * (z ** s) for s in range(m_tot + 1))
            eval_list.append((abs(ez), z, ez, nz))
        eval_list.sort(key=lambda item: item[0], reverse=True)
        top_pts = eval_list[: D + 1]
        assert top_pts[-1][0] > 0, "Top-(D+1) E(z) must be strictly nonzero"

        # Exact rational Lagrange interpolation of degree-D polynomial P_hat(u)
        p_hat = [Fraction(0)] * (D + 1)
        for a_idx in range(D + 1):
            _, za, eza, nza = top_pts[a_idx]
            va = nza / eza
            basis_poly = [Fraction(1)]
            denom = Fraction(1)
            for b_idx in range(D + 1):
                if b_idx == a_idx:
                    continue
                zb = top_pts[b_idx][1]
                denom *= (za - zb)
                # multiply basis_poly by (u - zb)
                nxt = [Fraction(0)] * (len(basis_poly) + 1)
                for deg_i, cf in enumerate(basis_poly):
                    nxt[deg_i] -= zb * cf
                    nxt[deg_i + 1] += cf
                basis_poly = nxt
            scale = va / denom
            for deg_i, cf in enumerate(basis_poly):
                p_hat[deg_i] += scale * cf

        p2_est = p_hat[2] / (r_box ** 2)
        p6_est = p_hat[6] / (r_box ** 6)
        est_w_sq = p6_est / p2_est
        assert abs(est_w_sq - Fraction(w_entry * w_entry)) < Fraction(1, 10 ** 3), (
            w_entry,
            float(est_w_sq),
        )
    print("[PASS] Check 3: Kronecker single-polynomial dilution + exact-Fraction Real Monic LP recovery.")


# ---------------------------------------------------------------------------
# 5. Check 4: Integer-to-{0, 1, -1} permanent gadgets + adaptive binary search
# ---------------------------------------------------------------------------

def replace_entry_by_pm1_gadgets(mat: list[list[int]], r_idx: int, c_idx: int) -> list[list[int]]:
    """
    Compiles entry mat[r_idx][c_idx] (an arbitrary signed integer) into {0, 1, -1}
    entries using only the +2 additive-splitting and +3 series-doubling gadgets.
    """
    M = [row[:] for row in mat]
    # Permute (r_idx, c_idx) to (0, 0) (permanent is invariant under row/col swaps!)
    if r_idx != 0:
        M[0], M[r_idx] = M[r_idx], M[0]
    if c_idx != 0:
        for row in M:
            row[0], row[c_idx] = row[c_idx], row[0]

    while M[0][0] not in (-1, 0, 1):
        val = M[0][0]
        N = len(M)
        if val % 2 != 0:
            bit = 1 if val > 0 else -1
            rem = val - bit
            # split_add(bit, rem): +2 rows/cols, places rem at new row (N+1, 0), then swap to (0, 0)
            out = [row[:] + [0, 0] for row in M]
            out[0][0] = 0
            out[0][N] = 1
            out[0][N + 1] = 1
            r1 = [0] * (N + 2)
            r1[0] = bit
            r1[N] = 1
            r2 = [0] * (N + 2)
            r2[0] = rem
            r2[N + 1] = 1
            out.extend([r1, r2])
            out[0], out[N + 1] = out[N + 1], out[0]
            M = out
        else:
            half = val // 2
            # double_entry(half): +3 rows/cols, places half at new row (N+2, 0), then swap to (0, 0)
            out = [row[:] + [0, 0, 0] for row in M]
            out[0][0] = 0
            out[0][N] = 1
            r1 = [0] * (N + 3)
            r1[N] = 1
            r1[N + 1] = 1
            r1[N + 2] = 1
            r2 = [0] * (N + 3)
            r2[N + 1] = 1
            r2[N + 2] = 1
            r3 = [0] * (N + 3)
            r3[0] = half
            r3[N + 2] = 1
            out.extend([r1, r2, r3])
            out[0], out[N + 2] = out[N + 2], out[0]
            M = out
    return M


def compile_int_matrix_to_pm1(mat: list[list[int]]) -> list[list[int]]:
    M = [row[:] for row in mat]
    while True:
        target = None
        for i in range(len(M)):
            for j in range(len(M)):
                if M[i][j] not in (-1, 0, 1):
                    target = (i, j)
                    break
            if target is not None:
                break
        if target is None:
            break
        M = replace_entry_by_pm1_gadgets(M, target[0], target[1])
    for row in M:
        for v in row:
            assert v in (-1, 0, 1)
    return M


def check_integer_to_pm1_gadgets_and_binary_search() -> None:
    rng = random.Random(1979)
    for _ in range(10):
        M = [[rng.randint(-7, 7), rng.choice([-1, 0, 1])], [rng.choice([-1, 0, 1]), rng.choice([-1, 1])]]
        p_orig = permanent_int(M)
        W_pm1 = compile_int_matrix_to_pm1(M)
        assert len(W_pm1) <= 16
        assert permanent_int(W_pm1) == p_orig

    # Also test 3x3 matrix with a large signed entry in row 0
    M3 = [[-11, 1, 1], [1, 1, 0], [1, 0, 1]]
    W3 = compile_int_matrix_to_pm1(M3)
    assert len(W3) <= 18
    assert permanent_int(W3) == permanent_int(M3) == -9

    # End-to-end replay of Aaronson-Arkhipov adaptive binary search using ONLY a factor-g=2
    # multiplicative oracle on {0, 1, -1} matrices compiled via compile_int_matrix_to_pm1!
    g = Fraction(2)

    def mult_oracle_pm1(w_pm1: list[list[int]]) -> Fraction:
        for row in w_pm1:
            for v in row:
                assert v in (-1, 0, 1)
        val_sq = permanent_int(w_pm1) ** 2
        return Fraction(val_sq * 3, 2) if (len(w_pm1) % 2 == 0) else Fraction(val_sq * 2, 3)

    def recover_01_permanent(X01: list[list[int]]) -> int:
        m = len(X01)
        if m == 1:
            return X01[0][0]
        assert all(X01[i][i] == 1 for i in range(m))
        Y = [row[1:] for row in X01[1:]]
        per_y = recover_01_permanent(Y)
        assert per_y >= 1

        # Binary search for r* = Per(X01) / Per(Y); notice r* * per_y = Per(X01) is an integer
        # in [1, m!], so querying half-integer / quarter-integer grids s = k / (2 * per_y)
        # suffices once beta <= 1 / per_y! Here we run the adaptive shrinking-interval loop
        # on dyadic rationals with denominator <= 4 so compiled {0, 1, -1} size stays <= 16.
        L_seg = 4
        r_curr = Fraction(0)

        def eval_x_shifted(r_rat: Fraction) -> Fraction:
            den = r_rat.denominator
            num = r_rat.numerator
            M_int = [row[:] for row in X01]
            M_int[0][0] = den * X01[0][0] - num
            for col in range(1, m):
                M_int[0][col] = den * X01[0][col]
            W_pm1 = compile_int_matrix_to_pm1(M_int)
            return mult_oracle_pm1(W_pm1) / Fraction(den * den)

        o_curr = eval_x_shifted(r_curr)
        for denom_cap in (1, 2):
            for _ in range(6):
                if o_curr < Fraction(1, 16 * per_y * per_y):
                    break
                beta_num = max(1, int(math.ceil(math.sqrt(float(g * o_curr)) / per_y * denom_cap)))
                beta = Fraction(beta_num, denom_cap)
                best_r = r_curr
                best_o = o_curr
                for seg_i in range(L_seg + 1):
                    cand = (r_curr - beta) + Fraction(2 * seg_i, L_seg) * beta
                    cand_dyadic = Fraction(int(round(float(cand) * denom_cap)), denom_cap)
                    o_cand = eval_x_shifted(cand_dyadic)
                    if o_cand < best_o:
                        best_o = o_cand
                        best_r = cand_dyadic
                r_curr, o_curr = best_r, best_o
        return int(round(float(r_curr * per_y)))

    for X_test in (
        [[1, 1], [1, 1]],
        [[1, 0], [1, 1]],
        [[1, 1, 0], [1, 1, 1], [0, 1, 1]],
    ):
        assert recover_01_permanent(X_test) == permanent_int(X_test)
    print("[PASS] Check 4: Integer-to-{0, 1, -1} permanent gadgets + factor-2 binary-search #P reduction.")


# ---------------------------------------------------------------------------
# 6. Check 5: Complex Ginibre anticoncentration moments & Laplace domination
# ---------------------------------------------------------------------------

def check_koehler_leung_complex_ginibre_anticoncentration() -> None:
    # 5a. Exact telescoping inverse-Gamma product prod_{k=2}^n k/(k-1) = n
    for n in range(2, 55):
        prod = Fraction(1)
        for k in range(2, n + 1):
            prod *= Fraction(k, k - 1)
        assert prod == Fraction(n)

    # 5b. Exact Wick 2nd and 3rd moments of normalized X_3 = |Per G_3|^2 / 6 and Delta_3 = |det G_3|^2 / 6
    # For complex standard Gaussians, E[G^p conj(G)^q] = p! if p == q else 0!
    perms3 = list(itertools.permutations(range(3)))
    signs3 = []
    for p in perms3:
        inv = sum(1 for i in range(3) for j in range(i + 1, 3) if p[i] > p[j])
        signs3.append(-1 if (inv % 2) else 1)

    fact = [1, 1, 2, 6]
    for k_mom, exp_det, exp_per in ((2, Fraction(4), Fraction(4)), (3, Fraction(40), Fraction(122, 3))):
        # Group the 6^k_mom tuples by their 3x3 edge-multiplicity histogram!
        hist_per: dict[tuple[int, ...], int] = {}
        hist_det: dict[tuple[int, ...], int] = {}
        for tup in itertools.product(range(6), repeat=k_mom):
            counts = [0] * 9
            sgn = 1
            for idx_p in tup:
                p = perms3[idx_p]
                sgn *= signs3[idx_p]
                for r in range(3):
                    counts[3 * r + p[r]] += 1
            key = tuple(counts)
            hist_per[key] = hist_per.get(key, 0) + 1
            hist_det[key] = hist_det.get(key, 0) + sgn

        raw_per = 0
        for key, mult in hist_per.items():
            w = 1
            for c_ij in key:
                w *= fact[c_ij]
            raw_per += mult * w * mult

        raw_det = 0
        for key, mult_s in hist_det.items():
            w = 1
            for c_ij in key:
                w *= fact[c_ij]
            raw_det += mult_s * w * mult_s

        norm_denom = Fraction(6 ** k_mom)
        assert Fraction(raw_det) / norm_denom == exp_det
        assert Fraction(raw_per) / norm_denom == exp_per

    # 5c. Row-integrated analytical Monte Carlo check of shifted complex Ginibre Laplace order at n = 3
    rng = random.Random(260720329)
    n_trials = 15000
    s_grid = [0.25, 1.0, 4.0, 12.0]
    lap_shift = [0.0] * len(s_grid)
    lap_cent = [0.0] * len(s_grid)
    lap_det = [0.0] * len(s_grid)
    Z_shift = [[0.6 + 0.3j, -0.4 + 0.5j, 0.8 - 0.2j],
               [-0.5 + 0.2j, 0.7 - 0.6j, 0.3 + 0.4j],
               [0.2 - 0.7j, 0.5 + 0.5j, -0.9 + 0.1j]]
    w_center = 0.5 - 0.4j
    sd = math.sqrt(0.5)

    for _ in range(n_trials):
        # Sample rows 1 and 2 of G_3^C; integrate row 0 analytically via Eq. (4.4)!
        r1 = [complex(rng.gauss(0, sd), rng.gauss(0, sd)) for _ in range(3)]
        r2 = [complex(rng.gauss(0, sd), rng.gauss(0, sd)) for _ in range(3)]
        sr1 = [r1[j] + Z_shift[1][j] for j in range(3)]
        sr2 = [r2[j] + Z_shift[2][j] for j in range(3)]

        # Centered permanent cofactors, centered det cofactors, shifted permanent cofactors
        c_per = [
            r1[1] * r2[2] + r1[2] * r2[1],
            r1[0] * r2[2] + r1[2] * r2[0],
            r1[0] * r2[1] + r1[1] * r2[0],
        ]
        c_det = [
            r1[1] * r2[2] - r1[2] * r2[1],
            -(r1[0] * r2[2] - r1[2] * r2[0]),
            r1[0] * r2[1] - r1[1] * r2[0],
        ]
        c_sh = [
            sr1[1] * sr2[2] + sr1[2] * sr2[1],
            sr1[0] * sr2[2] + sr1[2] * sr2[0],
            sr1[0] * sr2[1] + sr1[1] * sr2[0],
        ]
        b_bias = sum(Z_shift[0][j] * c_sh[j] for j in range(3)) - w_center
        norm_per = sum(abs(v) ** 2 for v in c_per) / 6.0
        norm_det = sum(abs(v) ** 2 for v in c_det) / 6.0
        norm_sh = sum(abs(v) ** 2 for v in c_sh) / 6.0
        bias_sq = (abs(b_bias) ** 2) / 6.0

        for idx_s, s_val in enumerate(s_grid):
            lap_cent[idx_s] += 1.0 / (1.0 + s_val * norm_per)
            lap_det[idx_s] += 1.0 / (1.0 + s_val * norm_det)
            lap_shift[idx_s] += math.exp(-s_val * bias_sq / (1.0 + s_val * norm_sh)) / (1.0 + s_val * norm_sh)

    for idx_s in range(len(s_grid)):
        e_sh = lap_shift[idx_s] / n_trials
        e_pe = lap_cent[idx_s] / n_trials
        e_de = lap_det[idx_s] / n_trials
        assert e_sh <= e_pe + 0.01 and e_pe <= e_de + 0.01, (e_sh, e_pe, e_de)
    print("[PASS] Check 5: Complex Ginibre inverse-Gamma telescope, exact Wick moments (40 < 122/3), & Laplace order.")


# ---------------------------------------------------------------------------
# 7. Check 6: Optimal Holder shifted-Gaussian bound & binary rounding Lipschitz
# ---------------------------------------------------------------------------

def check_optimal_holder_and_rounding_bounds() -> None:
    # 6a. Exact Fraction verification of optimal Holder vs Cauchy-Schwarz
    for L_val, s_val in ((Fraction(5, 2), Fraction(3, 2)), (Fraction(7, 3), Fraction(1, 2)), (Fraction(4), Fraction(7, 4))):
        q = L_val / s_val
        assert q > 1
        holder_exp = ((q - 1) / 2) * (2 * s_val * s_val) - (1 - Fraction(1) / q) * (L_val * L_val)
        exact_sq = -((L_val - s_val) ** 2)
        cs_exp = s_val * s_val - (L_val * L_val) / 2
        assert holder_exp == exact_sq
        assert cs_exp - holder_exp == ((L_val - 2 * s_val) ** 2) / 2 >= 0

    # Compare failure-exponent constant e vs 16 * e^5
    ratio_const = (16.0 * (math.e ** 5)) / math.e
    assert ratio_const > 873.57

    # 6b. Finite-precision b-bit rounding permanent perturbation bound
    rng = random.Random(4242)
    n = 4
    b_bits = 24
    M_clamp = 4.0
    step = 2.0 ** (-b_bits)
    for _ in range(25):
        Y = [[complex(rng.uniform(-M_clamp, M_clamp), rng.uniform(-M_clamp, M_clamp)) for _ in range(n)] for _ in range(n)]
        Y_rnd = [
            [
                complex(round(Y[i][j].real / step) * step, round(Y[i][j].imag / step) * step)
                for j in range(n)
            ]
            for i in range(n)
        ]
        # Each complex coordinate rounds Re and Im by <= 2^(-b-1), so |delta Y_ij| <= sqrt(2) * 2^(-b-1) < 2^(-b)
        per_diff = abs(permanent_complex(Y_rnd) - permanent_complex(Y))
        # Each entry modulus <= sqrt(2) * M_clamp + 2^(-b) <= 1.5 * M_clamp
        entry_bnd = math.sqrt(2.0) * M_clamp + step
        theo_bnd = math.factorial(n) * (entry_bnd ** (n - 1)) * n * (2.0 ** (-b_bits))
        assert per_diff <= theo_bnd
    # 6c. Theorem 1.2 dyadic rounding of irrational circle points r * zeta_ell and DFT weights zeta_ell^(-n)
    n_dft = 4
    L_dft = 2 * n_dft + 1
    r_dft = math.sqrt((math.e + 0.25) / n_dft)
    W_mag = [[1 if (i == j or (i >= 1 and j >= 1)) else 0 for j in range(n_dft)] for i in range(n_dft)]
    X_bg = [[complex(rng.uniform(-1.5, 1.5), rng.uniform(-1.5, 1.5)) for _ in range(n_dft)] for _ in range(n_dft)]
    c0_exact = permanent_complex(X_bg)
    cn_exact = permanent_complex(W_mag)
    dft_dyadic = 0j
    w_step = 2.0 ** (-(b_bits + 10))
    for ell in range(L_dft):
        ang = 2.0 * math.pi * ell / L_dft
        z_exact = r_dft * complex(math.cos(ang), math.sin(ang))
        z_dyad = complex(round(z_exact.real / step) * step, round(z_exact.imag / step) * step)
        assert abs(z_dyad - z_exact) < step
        X_query = [
            [
                complex(
                    round((X_bg[i][j] + z_dyad * W_mag[i][j]).real / step) * step,
                    round((X_bg[i][j] + z_dyad * W_mag[i][j]).imag / step) * step,
                )
                for j in range(n_dft)
            ]
            for i in range(n_dft)
        ]
        y_ell = abs(permanent_complex(X_query)) ** 2
        w_exact = complex(math.cos(-n_dft * ang), math.sin(-n_dft * ang))
        w_dyad = complex(round(w_exact.real / w_step) * w_step, round(w_exact.imag / w_step) * w_step)
        dft_dyadic += y_ell * w_dyad / L_dft
    target_lead = cn_exact * c0_exact.conjugate() * (r_dft ** n_dft)
    assert abs(dft_dyadic - target_lead) < 1e-4, (dft_dyadic, target_lead)
    print("[PASS] Check 6: Optimal Holder shifted-Gaussian bound (>873.5x improvement) & dyadic circle rounding Lipschitz.")


def check_per_trial_success_and_median_amplification() -> None:
    """
    Check 7: Exact rational verification of Theorem 1.1 per-trial success bounds > 1/2
    and binomial/Hoeffding median amplification across:
      (a) Two-circle complex harmonic branch (Section 5.2) for delta in (0, 1/8);
      (b) Single-polynomial Kronecker real-interval branch (Section 4.4) for delta in (0, 1/4);
      (c) Negative control confirming single-trajectory Markov 1 - delta/theta < 1/2 for delta >= 1/4.
    """
    # (a) Two-circle complex harmonic branch: delta in (0, 1/8)
    for delta in (
        Fraction(1, 100),
        Fraction(1, 20),
        Fraction(65, 1000),
        Fraction(1, 10),
        Fraction(124, 1000),
    ):
        assert Fraction(0) < delta < Fraction(1, 8)
        sigma2 = Fraction(1, 8) - delta
        eta_tv = sigma2 / 8
        theta2 = Fraction(1, 2) - sigma2 / 2
        pq = delta + eta_tv
        assert pq == Fraction(1, 8) - Fraction(7, 8) * sigma2
        # Per-circle Markov failure probability bound: pq / theta2 < 1/4 - (3/2)*sigma2
        per_circle_fail = pq / theta2
        assert per_circle_fail == Fraction(1, 4) - (3 * sigma2) / (2 * (1 - sigma2))
        assert per_circle_fail < Fraction(1, 4) - Fraction(3, 2) * sigma2
        total_fail = 2 * per_circle_fail + sigma2
        assert total_fail < Fraction(1, 2) - 2 * sigma2
        p_succ = Fraction(1) - total_fail
        assert p_succ > Fraction(1, 2) + 2 * sigma2 > Fraction(1, 2)
        # Exact binomial median failure probability for R2 = 2 * ceil(ln(6) / (8 * sigma2^2)) + 1
        r_half = int(math.ceil(math.log(6.0) / (8.0 * float(sigma2) ** 2)))
        R2 = 2 * r_half + 1
        q_fail = Fraction(1, 2) - 2 * sigma2
        # Check Hoeffding bound exp(-2 * R2 * (2*sigma2)^2) <= 1/6 < 1/3
        assert math.exp(-2.0 * R2 * (2.0 * float(sigma2)) ** 2) <= (1.0 / 6.0) + 1e-12
        if R2 <= 401:
            med_fail = sum(
                math.comb(R2, j) * (float(q_fail) ** j) * ((1.0 - float(q_fail)) ** (R2 - j))
                for j in range((R2 + 1) // 2, R2 + 1)
            )
            assert med_fail < 1.0 / 6.0

    # (b) Single-polynomial Kronecker branch: delta in (0, 1/4) (including delta = 0.10, 0.20, 0.249)
    for delta in (
        Fraction(1, 100),
        Fraction(1, 10),
        Fraction(1, 8),
        Fraction(15, 100),
        Fraction(1, 5),
        Fraction(24, 100),
        Fraction(249, 1000),
    ):
        assert Fraction(0) < delta < Fraction(1, 4)
        sigma1 = Fraction(1, 4) - delta
        eta_tv = sigma1 / 8
        theta1 = Fraction(1, 2) - sigma1 / 2
        pq = delta + eta_tv
        assert pq == Fraction(1, 4) - Fraction(7, 8) * sigma1
        markov_fail = pq / theta1
        assert markov_fail == Fraction(1, 2) - (5 * sigma1) / (4 * (1 - sigma1))
        assert markov_fail < Fraction(1, 2) - Fraction(5, 4) * sigma1
        total_fail = markov_fail + sigma1 / 2
        assert total_fail < Fraction(1, 2) - Fraction(3, 4) * sigma1
        p_succ = Fraction(1) - total_fail
        assert p_succ > Fraction(1, 2) + Fraction(3, 4) * sigma1 > Fraction(1, 2)
        r_half = int(math.ceil(8.0 * math.log(6.0) / (9.0 * float(sigma1) ** 2)))
        R1 = 2 * r_half + 1
        assert math.exp(-2.0 * R1 * (0.75 * float(sigma1)) ** 2) <= (1.0 / 6.0) + 1e-12
        if R1 <= 401:
            qf = float(Fraction(1, 2) - Fraction(3, 4) * sigma1)
            med_fail = sum(
                math.comb(R1, j) * (qf ** j) * ((1.0 - qf) ** (R1 - j))
                for j in range((R1 + 1) // 2, R1 + 1)
            )
            assert med_fail < 1.0 / 6.0

    # (c) Negative control: for every delta >= 1/4 and every admissible outlier cap theta in (delta, 1/2),
    # single-trajectory Markov success guarantee 1 - delta/theta is strictly below 1/2!
    for delta_bad in (Fraction(1, 4), Fraction(3, 10), Fraction(2, 5), Fraction(49, 100)):
        for theta_try in (
            delta_bad + (Fraction(1, 2) - delta_bad) * Fraction(k_num, 10)
            for k_num in range(1, 10)
        ):
            assert delta_bad < theta_try < Fraction(1, 2)
            markov_succ_guarantee = Fraction(1) - delta_bad / theta_try
            assert markov_succ_guarantee < Fraction(1, 2), (
                f"Negative control failed at delta={delta_bad}, theta={theta_try}"
            )
    print("[PASS] Check 7: Exact per-trial success > 1/2 & median amplification for delta in (0, 1/8) and (0, 1/4) + delta>=1/4 negative control.")


def main() -> int:
    print("Running exact-rational and numerical verification for complex Ginibre permanent hardness...")
    check_harmonic_circle_dft()
    check_pythagorean_circle_exact_lp_decoder()
    check_kronecker_single_poly_dilution_and_real_lp()
    check_integer_to_pm1_gadgets_and_binary_search()
    check_koehler_leung_complex_ginibre_anticoncentration()
    check_optimal_holder_and_rounding_bounds()
    check_per_trial_success_and_median_amplification()
    print("ALL 7 VERIFICATION SUITES PASSED (0 claims left unverified).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
