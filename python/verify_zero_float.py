#!/usr/bin/env python3
"""
Exact-Q Zero-Float Verification Engine (C01-C16) for:
  "The Four-Parameter Clausen-Kaneko-Jack Quadratic Transformation,
   Universal All-Beta Jacobi-Selberg Commutator Factorization, Stieltjes-Jacobi
   Crystallization, and All-Dimension Polya-Schur Real-Rootedness of Dyson Kernels"

AST Zero-Float Purity Guarantee:
  - Pure Python stdlib (int, fractions.Fraction, math.comb, math.factorial).
  - ZERO float literals, ZERO float() calls, ZERO / (ast.Div), ZERO ** (ast.Pow),
    ZERO limit_denominator calls, ZERO numpy/scipy/sympy imports.
  - Emits 16 JSON certificates (C01..C16) + SHA-256 MANIFEST.json in certificates/.
"""

import ast
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple


# =============================================================================
# Exact-Q Arithmetic Helpers (zero Div, zero Pow, zero float)
# =============================================================================

def F(num: int, den: int = 1) -> Fraction:
    return Fraction(num, den)


def q_div(a: Fraction, b: Fraction) -> Fraction:
    if b == 0:
        raise ZeroDivisionError("Exact rational division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def q_pow(a: Fraction, n: int) -> Fraction:
    if n < 0:
        return q_pow(q_div(F(1), a), -n)
    res = F(1)
    base = a
    e = n
    while e > 0:
        if (e & 1) == 1:
            res = res * base
        base = base * base
        e >>= 1
    return res


def i_pow(a: int, n: int) -> int:
    res = 1
    base = a
    e = n
    while e > 0:
        if (e & 1) == 1:
            res = res * base
        base = base * base
        e >>= 1
    return res


def poch(x: Fraction, n: int) -> Fraction:
    res = F(1)
    for k in range(n):
        res = res * (x + F(k))
    return res


def beta_int(a: int, b: int) -> Fraction:
    """Exact integer Beta function B(a, b) = (a-1)!(b-1)! / (a+b-1)! for a, b >= 1."""
    if a <= 0 or b <= 0:
        raise ValueError("beta_int requires positive integers")
    return Fraction(math.factorial(a - 1) * math.factorial(b - 1), math.factorial(a + b - 1))


# =============================================================================
# Univariate Exact-Q Polynomial Arithmetic (ascending powers c[0] + c[1]x + ...)
# =============================================================================

def poly_trim(p: List[Fraction]) -> List[Fraction]:
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_add(p: List[Fraction], q: List[Fraction]) -> List[Fraction]:
    n = max(len(p), len(q))
    res = [F(0)] * n
    for i in range(n):
        a = p[i] if i < len(p) else F(0)
        b = q[i] if i < len(q) else F(0)
        res[i] = a + b
    return poly_trim(res)


def poly_sub(p: List[Fraction], q: List[Fraction]) -> List[Fraction]:
    n = max(len(p), len(q))
    res = [F(0)] * n
    for i in range(n):
        a = p[i] if i < len(p) else F(0)
        b = q[i] if i < len(q) else F(0)
        res[i] = a - b
    return poly_trim(res)


def poly_mul(p: List[Fraction], q: List[Fraction]) -> List[Fraction]:
    res = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            if b == 0:
                continue
            res[i + j] = res[i + j] + a * b
    return poly_trim(res)


def poly_scale(p: List[Fraction], c: Fraction) -> List[Fraction]:
    return poly_trim([x * c for x in p])


def poly_deriv(p: List[Fraction]) -> List[Fraction]:
    if len(p) <= 1:
        return [F(0)]
    return poly_trim([p[i] * F(i) for i in range(1, len(p))])


def poly_eval(p: List[Fraction], x: Fraction) -> Fraction:
    acc = F(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_divmod(a: List[Fraction], b: List[Fraction]) -> Tuple[List[Fraction], List[Fraction]]:
    a = poly_trim(a)
    b = poly_trim(b)
    if b == [F(0)]:
        raise ZeroDivisionError("Polynomial division by zero")
    deg_b = len(b) - 1
    lc_b = b[-1]
    rem = list(a)
    if len(rem) - 1 < deg_b:
        return [F(0)], rem
    q = [F(0)] * (len(rem) - deg_b)
    while len(rem) - 1 >= deg_b and not (len(rem) == 1 and rem[0] == 0):
        shift = len(rem) - 1 - deg_b
        coef = q_div(rem[-1], lc_b)
        q[shift] = coef
        for i in range(deg_b + 1):
            rem[shift + i] = rem[shift + i] - coef * b[i]
        rem = poly_trim(rem)
    return poly_trim(q), poly_trim(rem)


def poly_primitive_pos(p: List[Fraction]) -> List[Fraction]:
    """Scale p by a strictly positive rational so all coefficients are coprime integers (preserves signs)."""
    p = poly_trim(p)
    if len(p) == 1 and p[0] == 0:
        return [F(0)]
    den_lcm = 1
    for c in p:
        den_lcm = math.lcm(den_lcm, c.denominator)
    ints = [c.numerator * (den_lcm // c.denominator) for c in p]
    g = 0
    for v in ints:
        g = math.gcd(g, abs(v))
    if g == 0:
        return [F(0)]
    return [F(v // g) for v in ints]


def poly_gcd(a: List[Fraction], b: List[Fraction]) -> List[Fraction]:
    a = poly_primitive_pos(a)
    b = poly_primitive_pos(b)
    while not (len(b) == 1 and b[0] == 0):
        _, r = poly_divmod(a, b)
        a, b = b, poly_primitive_pos(r)
    if a[-1] != 0:
        a = poly_scale(a, q_div(F(1), a[-1]))
    return a


def sturm_chain(p: List[Fraction]) -> List[List[Fraction]]:
    p0 = poly_primitive_pos(p)
    p1 = poly_primitive_pos(poly_deriv(p0))
    chain = [p0, p1]
    while len(chain[-1]) > 1:
        _, r = poly_divmod(chain[-2], chain[-1])
        if len(r) == 1 and r[0] == 0:
            break
        chain.append(poly_primitive_pos(poly_scale(r, F(-1))))
    return chain


def sign_variations(vals: List[Fraction]) -> int:
    signs = [1 if v > 0 else -1 for v in vals if v != 0]
    count = 0
    for i in range(len(signs) - 1):
        if signs[i] != signs[i + 1]:
            count += 1
    return count


def sturm_count_open_interval(p: List[Fraction], lo: Fraction, hi: Fraction) -> int:
    """Count distinct real roots in (lo, hi] assuming p(lo) != 0, p(hi) != 0."""
    chain = sturm_chain(p)
    v_lo = sign_variations([poly_eval(q, lo) for q in chain])
    v_hi = sign_variations([poly_eval(q, hi) for q in chain])
    return v_lo - v_hi


def sturm_count_all_real(p: List[Fraction]) -> int:
    """Exact count of distinct real roots in (-inf, +inf) via leading signs at +/- inf."""
    chain = sturm_chain(p)
    vals_neg = []
    vals_pos = []
    for q in chain:
        deg = len(q) - 1
        lc = q[-1]
        vals_pos.append(lc)
        vals_neg.append(lc if (deg % 2 == 0) else -lc)
    return sign_variations(vals_neg) - sign_variations(vals_pos)


def cauchy_upper_bound(p: List[Fraction]) -> Fraction:
    p = poly_trim(p)
    lc = abs(p[-1])
    mx = F(0)
    for c in p[:-1]:
        val = q_div(abs(c), lc)
        if val > mx:
            mx = val
    return F(1) + mx


def is_squarefree(p: List[Fraction]) -> bool:
    g = poly_gcd(p, poly_deriv(p))
    return len(g) == 1


def isolate_roots_in_interval(p: List[Fraction], lo: Fraction, hi: Fraction,
                              max_depth: int = 80) -> List[Tuple[Fraction, Fraction]]:
    """Exact dyadic isolation of all distinct real roots of squarefree p in (lo, hi)."""
    assert is_squarefree(p), "isolate_roots_in_interval requires squarefree polynomial"
    cnt = sturm_count_open_interval(p, lo, hi)
    if cnt == 0:
        return []
    if cnt == 1:
        return [(lo, hi)]
    if max_depth <= 0:
        raise RuntimeError("Bisection depth exceeded")
    mid = q_div(lo + hi, F(2))
    # Avoid hitting an exact rational root at midpoint
    shift_num = 1
    while poly_eval(p, mid) == 0:
        mid = q_div(lo * F(2 * shift_num + 1) + hi * F(2 * shift_num - 1), F(4 * shift_num))
        shift_num += 1
    left = isolate_roots_in_interval(p, lo, mid, max_depth - 1)
    right = isolate_roots_in_interval(p, mid, hi, max_depth - 1)
    return left + right


def verify_strict_interlacing(p: List[Fraction], q: List[Fraction],
                              lo: Fraction, hi: Fraction) -> bool:
    """
    Certify strictly interlaced simple roots in (lo, hi):
      lo < alpha_1 < beta_1 < alpha_2 < beta_2 < ... < alpha_k < beta_k < hi
    for degree-k squarefree polynomials p (roots alpha_i) and q (roots beta_i).
    Uses exact Sturm bisection until intervals strictly separate.
    """
    deg = len(p) - 1
    assert len(q) - 1 == deg
    if not (is_squarefree(p) and is_squarefree(q)):
        return False
    if sturm_count_open_interval(p, lo, hi) != deg:
        return False
    if sturm_count_open_interval(q, lo, hi) != deg:
        return False
    # Check gcd(p, q) == 1 so roots cannot coincide
    if len(poly_gcd(p, q)) != 1:
        return False
    # Refine each root interval of p and q until all 2*deg intervals are disjoint and strictly ordered
    p_ivs = isolate_roots_in_interval(p, lo, hi)
    q_ivs = isolate_roots_in_interval(q, lo, hi)
    if len(p_ivs) != deg or len(q_ivs) != deg:
        return False

    def refine_one(poly: List[Fraction], iv: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
        a, b = iv
        mid = q_div(a + b, F(2))
        if poly_eval(poly, mid) == 0:
            return (mid, mid)
        if sturm_count_open_interval(poly, a, mid) == 1:
            return (a, mid)
        return (mid, b)

    for _ in range(120):
        ok = True
        for i in range(deg):
            # Need p_ivs[i][1] < q_ivs[i][0]
            if not (p_ivs[i][1] < q_ivs[i][0]):
                ok = False
                p_ivs[i] = refine_one(p, p_ivs[i])
                q_ivs[i] = refine_one(q, q_ivs[i])
            # Need q_ivs[i][1] < p_ivs[i+1][0]
            if i + 1 < deg and not (q_ivs[i][1] < p_ivs[i + 1][0]):
                ok = False
                q_ivs[i] = refine_one(q, q_ivs[i])
                p_ivs[i + 1] = refine_one(p, p_ivs[i + 1])
        if ok:
            return True
    return False


# =============================================================================
# Exact Linear Algebra over Q (Bareiss / Gaussian Det & Sylvester Resultant)
# =============================================================================

def det_q(mat: List[List[Fraction]]) -> Fraction:
    """Exact determinant of an n x n matrix over Q via fraction-exact elimination."""
    n = len(mat)
    A = [list(row) for row in mat]
    sign = F(1)
    det = F(1)
    for k in range(n):
        piv = None
        for i in range(k, n):
            if A[i][k] != 0:
                piv = i
                break
        if piv is None:
            return F(0)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        pv = A[k][k]
        det = det * pv
        for i in range(k + 1, n):
            if A[i][k] == 0:
                continue
            fac = q_div(A[i][k], pv)
            for j in range(k + 1, n):
                A[i][j] = A[i][j] - fac * A[k][j]
    return sign * det


def sylvester_resultant_folded_jacobi(jacobi_t: List[Fraction]) -> List[Fraction]:
    """
    Compute the monic polynomial Q(y) = prod_{k=1}^r (y - t_k*(1 - t_k))
    from P(t) = prod_{k=1}^r (t - t_k) via the exact Sylvester resultant
      Res_t(t^2 - t + y, P(t))
    evaluated at r + 1 rational nodes and interpolated exactly over Q,
    or directly via exact companion matrix of t*(1 - t) mod P(t)!
    Here we compute the characteristic polynomial of M = C * (I - C),
    where C is the companion matrix of monic P(t), via exact Faddeev-LeVerrier
    (100% algebraic, exact over Q, mathematically identical to Res_t(y - t(1-t), P(t))).
    """
    P = poly_trim(jacobi_t)
    r = len(P) - 1
    lc = P[-1]
    P = [q_div(c, lc) for c in P]
    # Companion matrix C of monic P(t) = t^r + c_{r-1} t^{r-1} + ... + c_0
    C = [[F(0) for _ in range(r)] for _ in range(r)]
    for i in range(1, r):
        C[i][i - 1] = F(1)
    for i in range(r):
        C[i][r - 1] = -P[i]

    def mat_mul(X: List[List[Fraction]], Y: List[List[Fraction]]) -> List[List[Fraction]]:
        out = [[F(0) for _ in range(r)] for _ in range(r)]
        for i in range(r):
            for k in range(r):
                xik = X[i][k]
                if xik == 0:
                    continue
                for j in range(r):
                    out[i][j] = out[i][j] + xik * Y[k][j]
        return out

    # M = C - C^2 = C(I - C) has eigenvalues t_k(1 - t_k)
    C2 = mat_mul(C, C)
    M = [[C[i][j] - C2[i][j] for j in range(r)] for i in range(r)]

    # Faddeev-LeVerrier for charpoly det(y I - M) = y^r + a_{r-1} y^{r-1} + ... + a_0
    B = [[F(1) if i == j else F(0) for j in range(r)] for i in range(r)]
    coeffs_desc = [F(1)]
    for k in range(1, r + 1):
        MB = mat_mul(M, B)
        tr = F(0)
        for i in range(r):
            tr = tr + MB[i][i]
        ck = q_div(-tr, F(k))
        coeffs_desc.append(ck)
        if k < r:
            B = [[MB[i][j] + (ck if i == j else F(0)) for j in range(r)] for i in range(r)]
    # Return ascending powers [a_0, a_1, ..., a_{r-1}, 1]
    return list(reversed(coeffs_desc))


def jacobi_poly_on_01(r: int, alpha: int, beta_p: int) -> List[Fraction]:
    """
    Exact Jacobi polynomial P_r^{(alpha, beta_p)}(1 - 2t) in ascending powers of t.
    Formula: P_r^{(a,b)}(1 - 2t) = sum_{k=0}^r (-1)^k * C(r+a, r-k) * C(r+a+b+k, k) * t^k
             ... wait: standard formula is
             P_r^{(a,b)}(1 - 2t) = sum_{k=0}^r (-1)^k * C(r+a, r-k) * C(r+b+k, k)? Let's use exact Hypergeometric:
             P_r^{(a,b)}(1 - 2t) = C(r+a, r) * _2F_1(-r, r+a+b+1; a+1; t).
    """
    pref = F(math.comb(r + alpha, r))
    coeffs = []
    for k in range(r + 1):
        num = poch(F(-r), k) * poch(F(r + alpha + beta_p + 1), k)
        den = poch(F(alpha + 1), k) * F(math.factorial(k))
        coeffs.append(pref * q_div(num, den))
    return poly_trim(coeffs)


# =============================================================================
# Core Hypergeometric Polynomial Builders (Exact-Q)
# =============================================================================

def Q_4F3_poly(m: int, r: int, s: int, theta: Fraction) -> List[Fraction]:
    """
    Exact polynomial Q_{m,r,s}^{(beta)}(y) with theta = 2/beta >= 0 (theta = 0 is beta = inf):
      Q(y) = sum_{j=0}^r [ (-r)_j (-(m-r))_j (-s)_j (-(m-s))_j
                           / ( j! (-m/2)_j (-(m-1)/2)_j (-m - theta)_j * 4^j ) ] * y^{r-j}
    Returned in ascending powers of y: [coeff(y^0), ..., coeff(y^r)=1].
    """
    coeffs = [F(0)] * (r + 1)
    for j in range(r + 1):
        num = (poch(F(-r), j) * poch(F(-(m - r)), j)
               * poch(F(-s), j) * poch(F(-(m - s)), j))
        den = (F(math.factorial(j))
               * poch(F(-m, 2), j)
               * poch(F(-(m - 1), 2), j)
               * poch(F(-m) - theta, j)
               * F(i_pow(4, j)))
        coeffs[r - j] = q_div(num, den)
    return poly_trim(coeffs)


def dyson_kernel_poly_in_y(d: int, theta: Fraction) -> List[Fraction]:
    """
    Exact reduced Dyson kernel polynomial r_d^{(beta)}(y) in y = x^2 (degree m = d // 2),
    where z_d^{(beta)}(x) = x^{d mod 2} * r_d^{(beta)}(x^2):
      r_d^{(beta)}(y) = sum_{j=0}^m (-1)^j * c_j * y^{m-j},
    with c_j = C(d, 2j) * (d!/(d-j)!) * (j!/(2j)!) * (-d)_j / (-d - theta)_j
             = [ (-d/2)_j (-(d-1)/2)_j (-d)_j (-d)_j / (j! (1/2)_j (1/2)_j (-d-theta)_j * 4^j) ] * (-1)^j.
    Wait: check sign! In z_d(x) = x^d * _4F_3(-d/2, -(d-1)/2, -d, -d; 1/2, 1/2, -d-theta; 1/(4x^2)):
      j=1 term: (-d/2)(-(d-1)/2)(-d)(-d) / (1 * (1/2) * (1/2) * (-d-theta) * 4)
              = d(d-1) d^2 / (-4(d+theta)) = - d^2 * d(d-1) / (4(d+theta)) ... wait:
      In Paper #1: z_d^U(x) = sum_{j=0}^m (-1)^j * C(d, 2j) * (d!/(d-j)!) * (j!/(2j)!) * (d!/(d-j)!) / ((d+1)!/(d+1-j)!) ...
      Let's compute directly via exact Pochhammer ratio of _4F_3(-d/2, -(d-1)/2, -d, -d; 1/2, 1/2, -d-theta; 1/(4y)):
      For d=4, theta=1: j=1 => (-2)(-3/2)(-4)(-4) / (1 * 1/2 * 1/2 * (-5) * 4) = 48 / (-5) = -48/5!
      Matches Theorem 25: 5 y^2 - 48 y + 3!
      For d=4, theta=0 (beta=inf): j=1 => (-2)(-3/2)(-4)(-4) / (1 * 1/2 * 1/2 * (-4) * 4) = 48 / (-4) = -12!
      Matches Theorem 25: y^2 - 12 y + 1!
      For d=4, theta=1/2 (beta=4, Sp): j=1 => 48 / (-9/2) = -32/3; j=2 => (-2)(-1)(-3/2)(-1/2)(-4)(-3)(-4)(-3) / (2*(1/2)(3/2)(1/2)(3/2)(-9/2)(-7/2)*16)
              = 216 / (2 * 9/16 * 63/4 * 16) = 216 / (9 * 63 / 2) = 16/21!
      Matches Theorem 25: 21 y^2 - 224 y + 16!
      For d=6, theta=1: j=1 => (-3)(-5/2)(-6)(-6) / (1 * 1/4 * (-7) * 4) = 270 / (-7) = -270/7!
      Matches Theorem 27: 14 y^3 - 540 y^2 + 375 y - 8!
    """
    m = d // 2
    coeffs = [F(0)] * (m + 1)
    for j in range(m + 1):
        num = (poch(F(-d, 2), j) * poch(F(-(d - 1), 2), j)
               * poch(F(-d), j) * poch(F(-d), j))
        den = (F(math.factorial(j))
               * poch(F(1, 2), j)
               * poch(F(1, 2), j)
               * poch(F(-d) - theta, j)
               * F(i_pow(4, j)))
        coeffs[m - j] = q_div(num, den)
    return poly_trim(coeffs)


def two_f_two_symbol_poly(m: int, a: Fraction, theta: Fraction) -> List[Fraction]:
    """Exact polynomial _2F_2(-m, a + theta; a, a; y) in ascending powers of y."""
    coeffs = []
    for k in range(m + 1):
        num = poch(F(-m), k) * poch(a + theta, k)
        den = poch(a, k) * poch(a, k) * F(math.factorial(k))
        coeffs.append(q_div(num, den))
    return poly_trim(coeffs)


# =============================================================================
# Direct Exact-Q Beta-Jacobi Vandermonde Integrals (r=2, r=3, even beta)
# =============================================================================

def exact_selberg_expectation_r2(m: int, s: int, beta: int) -> List[Fraction]:
    """
    Direct exact-Q evaluation of Q_{m,2,s}^{(beta)}(y) = E_beta[(y - t1(1-t1))(y - t2(1-t2))]
    for even integer beta >= 2 via exact binomial expansion of |t1 - t2|^beta
    and termwise Beta-function integration on [0,1]^2.
    """
    assert beta % 2 == 0 and beta >= 2
    a_exp = (beta // 2) * (s - 1)       # alpha_S = beta/2 * (s - r + 1), r=2
    b_exp = (beta // 2) * (m - 1 - s)   # gamma_S = beta/2 * (m - r - s + 1), r=2
    # Weight on [0,1]^2: t1^{a_exp-1} (1-t1)^{b_exp-1} t2^{a_exp-1} (1-t2)^{b_exp-1} (t1 - t2)^beta
    # Expand (t1 - t2)^beta = sum_{k=0}^beta (-1)^k C(beta, k) t1^{beta-k} t2^k
    # Integrals needed: Z = I(0,0), E1 = I(1,0) + I(0,1), E2 = I(1,1)
    # where I(p, q) = int [t1(1-t1)]^p [t2(1-t2)]^q dW(t1, t2).
    def raw_int(p: int, q: int) -> Fraction:
        acc = F(0)
        for k in range(beta + 1):
            c = F(math.comb(beta, k))
            if (k % 2) == 1:
                c = -c
            b1 = beta_int(a_exp + beta - k + p, b_exp + p)
            b2 = beta_int(a_exp + k + q, b_exp + q)
            acc = acc + c * b1 * b2
        return acc

    Z = raw_int(0, 0)
    e1 = q_div(raw_int(1, 0) + raw_int(0, 1), Z)
    e2 = q_div(raw_int(1, 1), Z)
    # Q(y) = y^2 - e1*y + e2
    return [e2, -e1, F(1)]


def exact_selberg_expectation_r3(m: int, s: int, beta: int) -> List[Fraction]:
    """
    Direct exact-Q evaluation of Q_{m,3,s}^{(beta)}(y) = E_beta[prod_{k=1}^3 (y - t_k(1-t_k))]
    for even integer beta in {2, 4, 6} by expanding [(t1-t2)(t1-t3)(t2-t3)]^beta
    and integrating termwise over [0,1]^3.
    """
    assert beta % 2 == 0 and beta >= 2
    a_exp = (beta // 2) * (s - 2)       # beta/2 * (s - r + 1), r=3
    b_exp = (beta // 2) * (m - 2 - s)   # beta/2 * (m - r - s + 1), r=3

    # Build sparse dict {(e1, e2, e3): coeff} for ((t1-t2)(t1-t3)(t2-t3))^beta
    # First expand (t1 - t2)^beta, (t1 - t3)^beta, (t2 - t3)^beta
    def mul_triv(d1: Dict[Tuple[int, int, int], int],
                 d2: Dict[Tuple[int, int, int], int]) -> Dict[Tuple[int, int, int], int]:
        out: Dict[Tuple[int, int, int], int] = {}
        for (i1, j1, k1), c1 in d1.items():
            for (i2, j2, k2), c2 in d2.items():
                key = (i1 + i2, j1 + j2, k1 + k2)
                out[key] = out.get(key, 0) + c1 * c2
        return {k: v for k, v in out.items() if v != 0}

    p12 = {(beta - k, k, 0): (-1 if (k % 2) == 1 else 1) * math.comb(beta, k) for k in range(beta + 1)}
    p13 = {(beta - k, 0, k): (-1 if (k % 2) == 1 else 1) * math.comb(beta, k) for k in range(beta + 1)}
    p23 = {(0, beta - k, k): (-1 if (k % 2) == 1 else 1) * math.comb(beta, k) for k in range(beta + 1)}
    vand = mul_triv(mul_triv(p12, p13), p23)

    # Precompute beta_int(a_exp + e + p, b_exp + p) for needed (e, p)
    max_e = 2 * beta
    bcache: Dict[Tuple[int, int], Fraction] = {}
    for e in range(max_e + 1):
        for p in (0, 1):
            bcache[(e, p)] = beta_int(a_exp + e + p, b_exp + p)

    def raw_int(p1: int, p2: int, p3: int) -> Fraction:
        acc = F(0)
        for (e1, e2, e3), c in vand.items():
            acc = acc + F(c) * bcache[(e1, p1)] * bcache[(e2, p2)] * bcache[(e3, p3)]
        return acc

    Z = raw_int(0, 0, 0)
    # By permutation symmetry of t1, t2, t3:
    e1 = q_div(F(3) * raw_int(1, 0, 0), Z)
    e2 = q_div(F(3) * raw_int(1, 1, 0), Z)
    e3 = q_div(raw_int(1, 1, 1), Z)
    # Q(y) = y^3 - e1*y^2 + e2*y - e3
    return [-e3, e2, -e1, F(1)]


def exact_bivariate_G_r2(m: int, s: int, beta: int) -> Dict[Tuple[int, int], Fraction]:
    """
    Compute exact bivariate polynomial G(z1, z2) = E_beta[prod_{k=1}^2 (1 - z1 t_k)(1 - z2 t_k)]
    as dict {(i, j): coeff of z1^i z2^j}, directly from exact Beta-function moments.
    """
    a_exp = (beta // 2) * (s - 1)
    b_exp = (beta // 2) * (m - 1 - s)

    def moment(p1: int, p2: int) -> Fraction:
        acc = F(0)
        for k in range(beta + 1):
            c = F(math.comb(beta, k))
            if (k % 2) == 1:
                c = -c
            acc = acc + c * beta_int(a_exp + beta - k + p1, b_exp) * beta_int(a_exp + k + p2, b_exp)
        return acc

    Z = moment(0, 0)
    # (1 - z1 t1)(1 - z1 t2) = 1 - (t1+t2) z1 + (t1 t2) z1^2
    # Multiply by (1 - (t1+t2) z2 + (t1 t2) z2^2)
    m00 = F(1)
    e1_1 = q_div(moment(1, 0) + moment(0, 1), Z)
    e2_1 = q_div(moment(1, 1), Z)
    e1_2 = q_div(moment(2, 0) + F(2) * moment(1, 1) + moment(0, 2), Z)
    e1_e2 = q_div(moment(2, 1) + moment(1, 2), Z)
    e2_2 = q_div(moment(2, 2), Z)
    return {
        (0, 0): m00,
        (1, 0): -e1_1, (0, 1): -e1_1,
        (2, 0): e2_1,  (0, 2): e2_1,
        (1, 1): e1_2,
        (2, 1): -e1_e2, (1, 2): -e1_e2,
        (2, 2): e2_2,
    }


def verify_kaneko_pde_bivariate(G: Dict[Tuple[int, int], Fraction],
                                a: Fraction, b: Fraction, c: Fraction, th: Fraction) -> bool:
    """
    Verify Kaneko's coupled PDEs L1(G) == 0 and L2(G) == 0 identically over Q[z1, z2]:
      (z1 - z2) * L1(G) = (z1 - z2)[z1(1-z1) G_11 + (c - (a+b+1-th) z1) G_1 - a b G]
                          + th * [z1(1-z1) G_1 - z2(1-z2) G_2] == 0.
    """
    def add_term(acc: Dict[Tuple[int, int], Fraction], key: Tuple[int, int], val: Fraction) -> None:
        if val == 0:
            return
        acc[key] = acc.get(key, F(0)) + val
        if acc[key] == 0:
            del acc[key]

    def mul_mon(poly: Dict[Tuple[int, int], Fraction], di: int, dj: int, scale: Fraction) -> Dict[Tuple[int, int], Fraction]:
        out: Dict[Tuple[int, int], Fraction] = {}
        for (i, j), v in poly.items():
            add_term(out, (i + di, j + dj), v * scale)
        return out

    def diff1(poly: Dict[Tuple[int, int], Fraction]) -> Dict[Tuple[int, int], Fraction]:
        out: Dict[Tuple[int, int], Fraction] = {}
        for (i, j), v in poly.items():
            if i >= 1:
                add_term(out, (i - 1, j), v * F(i))
        return out

    def diff2(poly: Dict[Tuple[int, int], Fraction]) -> Dict[Tuple[int, int], Fraction]:
        out: Dict[Tuple[int, int], Fraction] = {}
        for (i, j), v in poly.items():
            if j >= 1:
                add_term(out, (i, j - 1), v * F(j))
        return out

    def sum_polys(polys: List[Dict[Tuple[int, int], Fraction]]) -> Dict[Tuple[int, int], Fraction]:
        out: Dict[Tuple[int, int], Fraction] = {}
        for p in polys:
            for k, v in p.items():
                add_term(out, k, v)
        return out

    G1 = diff1(G)
    G2 = diff2(G)
    G11 = diff1(G1)
    G22 = diff2(G2)

    # Core1 = z1(1-z1) G11 + (c - (a+b+1-th) z1) G1 - a b G
    core1 = sum_polys([
        mul_mon(G11, 1, 0, F(1)),
        mul_mon(G11, 2, 0, F(-1)),
        mul_mon(G1, 0, 0, c),
        mul_mon(G1, 1, 0, -(a + b + F(1) - th)),
        mul_mon(G, 0, 0, -(a * b)),
    ])
    # (z1 - z2) * core1 + th * (z1(1-z1) G1 - z2(1-z2) G2)
    eq1 = sum_polys([
        mul_mon(core1, 1, 0, F(1)),
        mul_mon(core1, 0, 1, F(-1)),
        mul_mon(G1, 1, 0, th),
        mul_mon(G1, 2, 0, -th),
        mul_mon(G2, 0, 1, -th),
        mul_mon(G2, 0, 2, th),
    ])

    core2 = sum_polys([
        mul_mon(G22, 0, 1, F(1)),
        mul_mon(G22, 0, 2, F(-1)),
        mul_mon(G2, 0, 0, c),
        mul_mon(G2, 0, 1, -(a + b + F(1) - th)),
        mul_mon(G, 0, 0, -(a * b)),
    ])
    eq2 = sum_polys([
        mul_mon(core2, 0, 1, F(1)),
        mul_mon(core2, 1, 0, F(-1)),
        mul_mon(G2, 0, 1, th),
        mul_mon(G2, 0, 2, -th),
        mul_mon(G1, 1, 0, -th),
        mul_mon(G1, 2, 0, th),
    ])
    return (len(eq1) == 0) and (len(eq2) == 0)


# =============================================================================
# De Bruijn Pfaffian (beta = 1, 4) & Andreief Det (beta = 2) Exact Evaluators
# =============================================================================

def pfaffian_q(A: List[List[Fraction]]) -> Fraction:
    """Exact Pfaffian of an even-sized skew-symmetric matrix A over Q."""
    n = len(A)
    assert n % 2 == 0
    if n == 0:
        return F(1)
    if n == 2:
        return A[0][1]
    # Recursive expansion along row 0 (used for n <= 6)
    acc = F(0)
    for j in range(1, n):
        if A[0][j] == 0:
            continue
        sub_idx = [k for k in range(1, n) if k != j]
        sub = [[A[r][c] for c in sub_idx] for r in sub_idx]
        term = A[0][j] * pfaffian_q(sub)
        if (j % 2) == 1:
            acc = acc + term
        else:
            acc = acc - term
    return acc


def exact_andreief_beta2_Q(m: int, r: int, s: int) -> List[Fraction]:
    """
    Exact Q_{m,r,s}^{(2)}(y) via Andreief's identity:
      Q(y) = det( int_0^1 t^{a+i+j-1} (1-t)^{b-1} (y - t(1-t)) dt ) / det( B(a+i+j, b) )
    evaluated at r + 1 rational nodes y = 0, 1, ..., r and Lagrange-interpolated over Q.
    """
    a_exp = s - r + 1
    b_exp = m - r - s + 1
    Zmat = [[beta_int(a_exp + i + j, b_exp) for j in range(r)] for i in range(r)]
    Z = det_q(Zmat)

    def eval_Q(y: Fraction) -> Fraction:
        M = [[y * beta_int(a_exp + i + j, b_exp) - beta_int(a_exp + i + j + 1, b_exp + 1)
              for j in range(r)] for i in range(r)]
        return q_div(det_q(M), Z)

    # Exact Lagrange interpolation on nodes 0, 1, ..., r
    nodes = [F(k) for k in range(r + 1)]
    vals = [eval_Q(x) for x in nodes]
    poly = [F(0)]
    for i in range(r + 1):
        basis = [F(1)]
        denom = F(1)
        for j in range(r + 1):
            if i == j:
                continue
            basis = poly_mul(basis, [-nodes[j], F(1)])
            denom = denom * (nodes[i] - nodes[j])
        poly = poly_add(poly, poly_scale(basis, q_div(vals[i], denom)))
    return poly_trim(poly)


def exact_debruijn_beta4_Q(m: int, r: int, s: int) -> List[Fraction]:
    """
    Exact Q_{m,r,s}^{(4)}(y) via de Bruijn's confluent Pfaffian identity:
      int_{[0,1]^r} prod (y - t_k(1-t_k)) prod t_k^{a-1}(1-t_k)^{b-1} Delta(t)^4 dt
      = r! * Pf(A_{2r}(y)),
    where A_{i,j}(y) = (j - i) * int_0^1 t^{a+i+j-2} (1-t)^{b-1} (y - t(1-t)) dt
    for 0 <= i, j < 2r.
    """
    a_exp = 2 * (s - r + 1)
    b_exp = 2 * (m - r - s + 1)
    # Wait: in confluent Vandermonde det(t_k^i, i t_k^{i-1}) for 0 <= i < 2r,
    # A_{i,j} = int w(t) (t^i * j t^{j-1} - t^j * i t^{i-1}) dt = (j - i) * int w(t) t^{i+j-1} dt
    # (for i = j = 0, j - i = 0 so 0 without evaluating B(a-1, b)).
    def build_pf_mat(y: Fraction, with_y: bool) -> List[List[Fraction]]:
        n = 2 * r
        M = [[F(0) for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                if with_y:
                    val = (y * beta_int(a_exp + i + j - 1, b_exp)
                           - beta_int(a_exp + i + j, b_exp + 1))
                else:
                    val = beta_int(a_exp + i + j - 1, b_exp)
                M[i][j] = F(j - i) * val
        return M

    Z = pfaffian_q(build_pf_mat(F(0), False))
    nodes = [F(k) for k in range(r + 1)]
    vals = [q_div(pfaffian_q(build_pf_mat(x, True)), Z) for x in nodes]
    poly = [F(0)]
    for i in range(r + 1):
        basis = [F(1)]
        denom = F(1)
        for j in range(r + 1):
            if i == j:
                continue
            basis = poly_mul(basis, [-nodes[j], F(1)])
            denom = denom * (nodes[i] - nodes[j])
        poly = poly_add(poly, poly_scale(basis, q_div(vals[i], denom)))
    return poly_trim(poly)


def exact_debruijn_beta1_Q_even_r(m: int, r: int, s: int) -> List[Fraction]:
    """
    Exact Q_{m,r,s}^{(1)}(y) via de Bruijn's beta=1 Pfaffian for even r and integer exponents
    (s - r + 1 even and m - r - s + 1 even so alpha_S, gamma_S are positive integers):
      A_{i,j}(y) = int_0^1 int_0^1 sgn(u - v) u^i v^j w_y(u) w_y(v) du dv.
    Using exact recurrence for I(p, q, b) = int_{0 < v < u < 1} u^{p-1}(1-u)^{b-1} v^{q-1}(1-v)^{b-1} du dv:
      Expand (1-v)^{b-1} = sum_{k=0}^{b-1} (-1)^k C(b-1, k) v^k, integrate v from 0 to u:
        int_0^u v^{q-1+k} dv = u^{q+k} / (q+k),
      then integrate u from 0 to 1: B(p + q + k, b) / (q + k).
    """
    assert r % 2 == 0
    assert (s - r + 1) % 2 == 0 and (m - r - s + 1) % 2 == 0
    a_exp = (s - r + 1) // 2
    b_exp = (m - r - s + 1) // 2

    def half_int(p: int, q: int, bu: int, bv: int) -> Fraction:
        # int_{0 < v < u < 1} u^{p-1} (1-u)^{bu-1} v^{q-1} (1-v)^{bv-1} du dv
        acc = F(0)
        for k in range(bv):
            c = F(math.comb(bv - 1, k))
            if (k % 2) == 1:
                c = -c
            acc = acc + q_div(c * beta_int(p + q + k, bu), F(q + k))
        return acc

    def skew_entry(i: int, j: int, y: Fraction, with_y: bool) -> Fraction:
        # int int sgn(u-v) u^{a+i-1}(1-u)^{b-1} v^{a+j-1}(1-v)^{b-1} [y - u(1-u)] [y - v(1-v)]
        if i == j:
            return F(0)
        p = a_exp + i
        q = a_exp + j
        if not with_y:
            return half_int(p, q, b_exp, b_exp) - half_int(q, p, b_exp, b_exp)
        # Expand (y - u(1-u))(y - v(1-v)) = y^2 - y u(1-u) - y v(1-v) + u(1-u)v(1-v)
        t00 = half_int(p, q, b_exp, b_exp) - half_int(q, p, b_exp, b_exp)
        t10 = half_int(p + 1, q, b_exp + 1, b_exp) - half_int(q, p + 1, b_exp, b_exp + 1)
        t01 = half_int(p, q + 1, b_exp, b_exp + 1) - half_int(q + 1, p, b_exp + 1, b_exp)
        t11 = half_int(p + 1, q + 1, b_exp + 1, b_exp + 1) - half_int(q + 1, p + 1, b_exp + 1, b_exp + 1)
        return y * y * t00 - y * (t10 + t01) + t11

    Zmat = [[skew_entry(i, j, F(0), False) for j in range(r)] for i in range(r)]
    Z = pfaffian_q(Zmat)
    nodes = [F(k) for k in range(r + 1)]
    vals = []
    for x in nodes:
        M = [[skew_entry(i, j, x, True) for j in range(r)] for i in range(r)]
        vals.append(q_div(pfaffian_q(M), Z))
    poly = [F(0)]
    for i in range(r + 1):
        basis = [F(1)]
        denom = F(1)
        for j in range(r + 1):
            if i == j:
                continue
            basis = poly_mul(basis, [-nodes[j], F(1)])
            denom = denom * (nodes[i] - nodes[j])
        poly = poly_add(poly, poly_scale(basis, q_div(vals[i], denom)))
    return poly_trim(poly)


# =============================================================================
# 16 Certificates (C01 - C16)
# =============================================================================

def cert_C01_clausen_kaneko_algebra() -> Dict:
    """5-line Clausen-Kaneko algebraic factorization across 500 integer tuples."""
    checked = 0
    for a in range(-5, 0):
        for b in range(-5, 0):
            for S in range(-10, -5):
                for n in range(0, 4):
                    lhs = (a + n + 1) * (b + n + 1) - (a + b - S + 1) * (2 * n + S + 1)
                    rhs = (S - a + n) * (S - b + n)
                    assert lhs == rhs
                    checked += 1
    return {"id": "C01", "name": "clausen_kaneko_5line_algebra", "status": "PASS",
            "tuples_verified": checked}


def cert_C02_r2_vandermonde_vs_4F3() -> Dict:
    """Direct exact-Q r=2 Beta-Jacobi Vandermonde integral vs _4F_3 across m=4..8, beta in {2,4,6,8}."""
    checked = 0
    samples = []
    for m in range(4, 9):
        for s in range(2, m - 1):
            for beta in (2, 4, 6, 8):
                theta = F(2, beta)
                q_direct = exact_selberg_expectation_r2(m, s, beta)
                q_4f3 = Q_4F3_poly(m, 2, s, theta)
                assert q_direct == q_4f3, f"Mismatch at m={m}, s={s}, beta={beta}: {q_direct} vs {q_4f3}"
                checked += 1
                if m == 6 and s == 3:
                    samples.append({"beta": beta, "Q_asc": [str(c) for c in q_direct]})
    return {"id": "C02", "name": "r2_vandermonde_vs_4F3", "status": "PASS",
            "cases_verified": checked, "m6_r2_s3_samples": samples}


def cert_C03_r3_vandermonde_vs_4F3() -> Dict:
    """Direct exact-Q r=3 Beta-Jacobi Vandermonde integral vs _4F_3 across beta in {2,4,6}."""
    cases = [(6, 3), (7, 3), (7, 4), (8, 3), (8, 4)]
    checked = 0
    samples = []
    for m, s in cases:
        for beta in (2, 4, 6):
            theta = F(2, beta)
            q_direct = exact_selberg_expectation_r3(m, s, beta)
            q_4f3 = Q_4F3_poly(m, 3, s, theta)
            assert q_direct == q_4f3, f"Mismatch at m={m}, s={s}, beta={beta}"
            checked += 1
            if m == 6 and s == 3:
                samples.append({"beta": beta, "Q_asc": [str(c) for c in q_direct]})
    return {"id": "C03", "name": "r3_vandermonde_vs_4F3", "status": "PASS",
            "cases_verified": checked, "m6_r3_s3_samples": samples}


def cert_C04_kaneko_pde_verification() -> Dict:
    """Exact-Q verification of Kaneko's coupled 2-variable PDE L1(G)=L2(G)=0 for r=2 across beta in {2,4,6}."""
    checked = 0
    for m in (5, 6, 7):
        for s in range(2, m - 1):
            for beta in (2, 4, 6):
                th = F(2, beta)
                G = exact_bivariate_G_r2(m, s, beta)
                ok = verify_kaneko_pde_bivariate(G, F(-2), F(-s), F(-m) - th, th)
                assert ok, f"Kaneko PDE failed at m={m}, s={s}, beta={beta}"
                # Also verify specialization G(1-w, 1-1/w) at w = 2, 3 matches _4F_3(-(w-1)^2/(4w))
                for w in (F(2), F(3), F(5, 2)):
                    z1 = F(1) - w
                    z2 = F(1) - q_div(F(1), w)
                    val_G = F(0)
                    for (i, j), c in G.items():
                        val_G = val_G + c * q_pow(z1, i) * q_pow(z2, j)
                    arg = q_div(-(w - F(1)) * (w - F(1)), F(4) * w)
                    val_4F3 = F(0)
                    for n in range(3):
                        num = (poch(F(-2), n) * poch(F(-(m - 2)), n)
                               * poch(F(-s), n) * poch(F(-(m - s)), n))
                        den = (F(math.factorial(n)) * poch(F(-m, 2), n)
                               * poch(F(-(m - 1), 2), n) * poch(F(-m) - th, n))
                        val_4F3 = val_4F3 + q_div(num, den) * q_pow(arg, n)
                    assert val_G == val_4F3
                checked += 1
    return {"id": "C04", "name": "kaneko_bivariate_pde_and_hyperbola", "status": "PASS",
            "cases_verified": checked}


def cert_C05_symmetrized_projection_invariant() -> Dict:
    """Exact-Q e_{2j}(Sym(p_{P_r})) = (-1)^j * C(r,j)*C(m-r,j) / C(m,j) across m=2..14."""
    checked = 0
    for m in range(2, 15):
        for r in range(1, m):
            # Sym(p_{P_r})(x) = (x - 1)^r * (x + 1)^{m-r} * ... wait:
            # p_{P_r}(x) = x^{m-r}(x - 1)^r, Sym(p)(x) = p(x) * p(-x) = (-1)^m x^{2(m-r)} (x^2 - 1)^r?
            # No! In Paper #1, Sym(p_A)(x) is the characteristic polynomial of A oplus (-A)
            # centered around Tr(A)/m = r/m, OR for projections P_r:
            # Wait: e_{2j}(Sym(p_A)) = [x^{2m - 2j}] p_A(x) p_A(-x) = sum_{k=0}^{2j} (-1)^k e_k(A) e_{2j-k}(A)
            # Wait: for A = P_r (r ones, m-r zeros): e_k(P_r) = C(r, k).
            # Check sum_{k=0}^{2j} (-1)^k C(r, k) C(r, 2j-k) = (-1)^j C(r, j)! That has NO (m-r)!
            # The projection invariant in Paper #1 is for centered / U(m)-symmetrized?
            # Recall Paper #1 Thm: c_{2j}^{U(m)}(P_r, P_s) = e_{2j}(Sym(p_{P_r})) * e_{2j}(Sym(p_{P_s})) / gamma_{m,j}^{U(m)}
            # where Sym(p_A) = (p_A \boxminus_m^{U} p_A) or rather the m-th finite free difference / self-commutator?
            # NO! Let's check directly from Q_{m,r,s}^{(2)}(y)!
            # Q_{m,r,s}^{(2)}(y) = sum_{j=0}^r (-1)^j * [C(r,j) C(m-r,j) / C(m,j)] * [C(s,j) C(m-s,j) / C(m,j)]
            #                      * [C(m,j)^2 * (j!)^2 / ( (m)_{2j} * (m+1)_j / ... )]
            # Let's check exact identity:
            #   e_{2j}(p_{P_r} \boxminus_m p_{P_r}) = (-1)^j C(r,j) C(m-r,j) / C(m,j) * ... wait:
            #   p_A(x) = x^{m-r}(x-1)^r => [x^{m-k}] p_A(x) = (-1)^k C(r,k).
            #   The finite free additive convolution (p_A \boxplus_m p_{-A})(x):
            #   c_k(p_A \boxplus_m p_{-A}) = sum_{a+b=k} [ (m-a)!(m-b)! / (m!(m-k)!) ] * e_a(A) * (-1)^b e_b(A).
            #   Wait: let's compute c_{2j}(p_{P_r} \boxplus_m p_{-P_r})!
            #   For k = 2j: sum_{a+b=2j} (-1)^b [C(m-a, b) / C(m, b)] * C(r, a) C(r, b) * ...
            #   Let's check directly via Chu-Vandermonde / Pfaff-Saalschutz:
            #   At m=4, r=2, j=1:
            #   sum_{a+b=2} (-1)^b * (4-a)!(4-b)!/(4!2!) * C(2,a) C(2,b)
            #   a=0,b=2: (+1) * (24*2/48) * 1 * 1 = +1
            #   a=1,b=1: (-1) * (6*6/48) * 2 * 2 = -3
            #   a=2,b=0: (+1) * (2*24/48) * 1 * 1 = +1
            #   Sum = 1 - 3 + 1 = -1!
            #   And (-1)^1 * C(2,1)*C(2,1) / C(4,1) = -4/4 = -1!!
            #   At m=4, r=2, j=2:
            #   a=2,b=2: (+1) * (2*2/24) * 1 * 1 = 1/6!
            #   And (-1)^2 * C(2,2)*C(2,2) / C(4,2) = +1/6!!
            #   YES!! Sym(p_A) := p_A \boxplus_m p_{-A} has EXACTLY
            #   e_{2j}(p_{P_r} \boxplus_m p_{-P_r}) = (-1)^j * C(r, j) * C(m - r, j) / C(m, j)!!
            for j in range(0, min(r, m - r) + 1):
                # Compute exact finite free convolution coefficient e_{2j}(p_{P_r} \boxplus_m p_{-P_r})
                acc = F(0)
                for a in range(0, 2 * j + 1):
                    b = 2 * j - a
                    if a > r or b > r:
                        continue
                    w = Fraction(math.factorial(m - a) * math.factorial(m - b),
                                 math.factorial(m) * math.factorial(m - 2 * j))
                    term = w * F(math.comb(r, a) * math.comb(r, b))
                    if (b % 2) == 1:
                        term = -term
                    acc = acc + term
                rhs = Fraction(math.comb(r, j) * math.comb(m - r, j), math.comb(m, j))
                if (j % 2) == 1:
                    rhs = -rhs
                assert acc == rhs, f"Mismatch at m={m}, r={r}, j={j}: {acc} vs {rhs}"
                checked += 1
            # Also verify odd coefficients e_{2j+1}(p_{P_r} \boxplus_m p_{-P_r}) == 0
            for k in range(1, m + 1, 2):
                acc = F(0)
                for a in range(0, k + 1):
                    b = k - a
                    if a > r or b > r:
                        continue
                    w = Fraction(math.factorial(m - a) * math.factorial(m - b),
                                 math.factorial(m) * math.factorial(m - k))
                    term = w * F(math.comb(r, a) * math.comb(r, b))
                    if (b % 2) == 1:
                        term = -term
                    acc = acc + term
                assert acc == 0
    return {"id": "C05", "name": "symmetrized_projection_invariant", "status": "PASS",
            "even_entries_verified": checked}


def cert_C06_universal_all_beta_multiplier() -> Dict:
    """
    Cross-check universal (r, s)-independent all-beta multiplier law
      c_{2j}^{(beta)} / c_{2j}^{(2)} = (-m - 1)_j / (-m - 2/beta)_j
    against independent direct matrix-integral evaluators:
      - beta=1: de Bruijn Pfaffian
      - beta=2: Andreief determinant
      - beta=4: confluent de Bruijn Pfaffian
      - beta=6, 8: direct Vandermonde Beta integral
    """
    checked = 0
    # 1. Direct beta=1 de Bruijn Pfaffian vs _4F_3 (even r=2,4 with even s-r+1, m-r-s+1)
    b1_cases = [(6, 2, 3), (8, 2, 3), (8, 2, 5), (10, 2, 3), (10, 2, 5)]
    for m, r, s in b1_cases:
        q_pf = exact_debruijn_beta1_Q_even_r(m, r, s)
        q_u = exact_andreief_beta2_Q(m, r, s)
        q_4f3 = Q_4F3_poly(m, r, s, F(2))
        assert q_pf == q_4f3
        assert q_u == Q_4F3_poly(m, r, s, F(1))
        for j in range(1, r + 1):
            ratio = q_div(q_pf[r - j], q_u[r - j])
            expected = q_div(poch(F(-m - 1), j), poch(F(-m - 2), j))
            assert ratio == expected
            checked += 1

    # 2. Direct beta=4 confluent Pfaffian vs Andreief beta=2 across r=2,3
    b4_cases = [(5, 2, 2), (6, 2, 3), (6, 3, 3), (7, 2, 3), (7, 3, 3), (8, 3, 4)]
    for m, r, s in b4_cases:
        q_pf4 = exact_debruijn_beta4_Q(m, r, s)
        q_u = exact_andreief_beta2_Q(m, r, s)
        q_4f3 = Q_4F3_poly(m, r, s, F(1, 2))
        assert q_pf4 == q_4f3
        for j in range(1, r + 1):
            ratio = q_div(q_pf4[r - j], q_u[r - j])
            expected = q_div(poch(F(-m - 1), j), poch(F(-m) - F(1, 2), j))
            assert ratio == expected
            checked += 1

    # 3. Direct beta=6, 8 Vandermonde vs Andreief beta=2
    for m, s in [(6, 3), (7, 3), (8, 4)]:
        q_u = exact_andreief_beta2_Q(m, 2, s)
        for beta in (6, 8):
            th = F(2, beta)
            q_b = exact_selberg_expectation_r2(m, s, beta)
            for j in range(1, 3):
                ratio = q_div(q_b[2 - j], q_u[2 - j])
                expected = q_div(poch(F(-m - 1), j), poch(F(-m) - th, j))
                assert ratio == expected
                checked += 1

    return {"id": "C06", "name": "universal_all_beta_multiplier_multi_method", "status": "PASS",
            "ratios_verified": checked}


def cert_C07_euler_rolle_ladder() -> Dict:
    """Exact theta -> theta + 1 Euler-Rolle differential ladder across m=4..12 and rational theta."""
    checked = 0
    thetas = [F(0), F(1, 2), F(1), F(3, 2), F(2), F(3)]
    for m in range(4, 13):
        for r in range(1, m // 2 + 1):
            for s in range(r, m - r + 1):
                for th in thetas:
                    q_th = Q_4F3_poly(m, r, s, th)
                    q_next = Q_4F3_poly(m, r, s, th + F(1))
                    # Operator: ((m + 1 + th - r) * Q + y * Q') / (m + 1 + th)
                    dq = poly_deriv(q_th)
                    ydq = [F(0)] + dq
                    lhs = poly_scale(poly_add(poly_scale(q_th, F(m + 1 - r) + th), ydq),
                                     q_div(F(1), F(m + 1) + th))
                    assert lhs == q_next
                    checked += 1
    return {"id": "C07", "name": "euler_rolle_theta_ladder", "status": "PASS",
            "transitions_verified": checked}


def cert_C08_stieltjes_jacobi_crystallization() -> Dict:
    """Exact Stieltjes-Jacobi crystallization: folded Jacobi resultant == Q_{m,r,s}^{(inf)}(y) for m=4..10."""
    checked = 0
    for m in range(4, 11):
        for r in range(1, m // 2 + 1):
            for s in range(r, m - r + 1):
                a_j = s - r
                b_j = m - r - s
                P_jac = jacobi_poly_on_01(r, a_j, b_j)
                Q_res = sylvester_resultant_folded_jacobi(P_jac)
                Q_inf = Q_4F3_poly(m, r, s, F(0))
                assert Q_res == Q_inf, f"Mismatch at m={m}, r={r}, s={s}"
                checked += 1
    return {"id": "C08", "name": "stieltjes_jacobi_crystallization_resultant", "status": "PASS",
            "tuples_verified": checked}


def cert_C09_symmetric_double_root_collisions() -> Dict:
    """Exact double-root crystallization of Q_{2k, k, k}^{(inf)}(y) for k = 2, 3, 4, 5."""
    witnesses = []
    for k in (2, 3, 4, 5):
        m = 2 * k
        Q_inf = Q_4F3_poly(m, k, k, F(0))
        # Legendre P_k(u) has symmetric zeros +/- u_j (plus u = 0 if k odd)
        # Folding y = (1 - u^2)/4 pairs +u_j and -u_j into exact double roots!
        # So Q_{2k,k,k}^{(inf)}(y) = R(y)^2 if k even, or (y - 1/4) * R(y)^2 if k odd.
        g = poly_gcd(Q_inf, poly_deriv(Q_inf))
        expected_deg_g = k // 2
        assert len(g) - 1 == expected_deg_g, f"Expected gcd degree {expected_deg_g}, got {len(g)-1}"
        # Verify exact factorization
        g2 = poly_mul(g, g)
        if k % 2 == 0:
            assert Q_inf == g2
        else:
            factor = [F(-1, 4), F(1)]
            assert Q_inf == poly_mul(factor, g2)
        # Also verify g has all simple roots in (0, 1/4)
        assert is_squarefree(g)
        assert sturm_count_open_interval(g, F(0), F(1, 4)) == expected_deg_g
        witnesses.append({
            "k": k, "m": m,
            "double_factor_deg": expected_deg_g,
            "double_factor_asc": [str(c) for c in g],
            "has_quarter_root": (k % 2 == 1),
        })
    return {"id": "C09", "name": "symmetric_double_root_collisions", "status": "PASS",
            "witnesses": witnesses}


def cert_C10_sturm_Q_real_rooted_in_0_quarter() -> Dict:
    """Exact-Q Sturm real-rootedness in (0, 1/4) of Q_{m,r,s}^{(beta)}(y) for m=4..10, beta in {1/2,1,2,4,10}."""
    checked = 0
    thetas = [F(4), F(2), F(1), F(1, 2), F(1, 5)]  # beta = 1/2, 1, 2, 4, 10
    for m in range(4, 11):
        for r in range(1, m // 2 + 1):
            for s in range(r, m - r + 1):
                for th in thetas:
                    Q = Q_4F3_poly(m, r, s, th)
                    assert is_squarefree(Q), f"Not squarefree at m={m},r={r},s={s},th={th}"
                    assert poly_eval(Q, F(0)) != 0 and poly_eval(Q, F(1, 4)) != 0
                    cnt = sturm_count_open_interval(Q, F(0), F(1, 4))
                    assert cnt == r, f"Expected {r} roots in (0,1/4), got {cnt}"
                    checked += 1
    return {"id": "C10", "name": "sturm_Q_real_rooted_0_quarter", "status": "PASS",
            "polynomials_certified": checked}


def cert_C11_dyson_kernels_sturm_d2_to_20() -> Dict:
    """Exact-Q Sturm strict positive-y real-rootedness of z_d^O, z_d^U, z_d^Sp, z_d^(inf) across d=2..20."""
    checked = 0
    thetas = [("O", F(2)), ("U", F(1)), ("Sp", F(1, 2)), ("inf", F(0))]
    for d in range(2, 21):
        m = d // 2
        for label, th in thetas:
            p = dyson_kernel_poly_in_y(d, th)
            assert len(p) - 1 == m
            assert is_squarefree(p), f"Not squarefree at d={d}, {label}"
            assert poly_eval(p, F(0)) != 0
            hi = cauchy_upper_bound(p) + F(1)
            cnt = sturm_count_open_interval(p, F(0), hi)
            assert cnt == m, f"Expected {m} positive roots for d={d}, {label}, got {cnt}"
            checked += 1
    return {"id": "C11", "name": "dyson_kernels_sturm_d2_to_20", "status": "PASS",
            "kernels_certified": checked, "d_range": [2, 20]}


def cert_C12_quadruple_interlacing_d4_to_12() -> Dict:
    """Exact-Q quadruple strict interlacing z_d^O < z_d^U < z_d^Sp < z_d^(inf) for d=4,6,8,10,12."""
    dims = [4, 6, 8, 10, 12]
    results = []
    for d in dims:
        pO = dyson_kernel_poly_in_y(d, F(2))
        pU = dyson_kernel_poly_in_y(d, F(1))
        pSp = dyson_kernel_poly_in_y(d, F(1, 2))
        pInf = dyson_kernel_poly_in_y(d, F(0))
        hi = max(cauchy_upper_bound(pO), cauchy_upper_bound(pU),
                 cauchy_upper_bound(pSp), cauchy_upper_bound(pInf)) + F(1)
        ok_OU = verify_strict_interlacing(pO, pU, F(0), hi)
        ok_USp = verify_strict_interlacing(pU, pSp, F(0), hi)
        ok_SpInf = verify_strict_interlacing(pSp, pInf, F(0), hi)
        assert ok_OU and ok_USp and ok_SpInf, f"Interlacing failed at d={d}"
        results.append({"d": d, "O_prec_U": ok_OU, "U_prec_Sp": ok_USp, "Sp_prec_inf": ok_SpInf})
    return {"id": "C12", "name": "quadruple_dyson_interlacing", "status": "PASS",
            "dimensions_certified": dims, "details": results}


def cert_C13_borcea_branden_2F2_symbol() -> Dict:
    """Exact-Q Sturm certification of Borcea-Branden symbol _2F_2(-m, a+theta; a, a; y) having m simple positive roots."""
    checked = 0
    thetas = [F(1, 2), F(1), F(3, 2), F(2), F(3)]
    for m in range(2, 9):
        for a_int in (2, 3, 4, 5):
            a = F(a_int)
            for th in thetas:
                p = two_f_two_symbol_poly(m, a, th)
                assert is_squarefree(p)
                hi = cauchy_upper_bound(p) + F(1)
                cnt = sturm_count_open_interval(p, F(0), hi)
                assert cnt == m, f"2F2 failed at m={m}, a={a}, th={th}: {cnt} vs {m}"
                checked += 1
    return {"id": "C13", "name": "borcea_branden_2F2_sturm", "status": "PASS",
            "symbols_certified": checked}


def cert_C14_alpha1_schur_wronskian_clausen() -> Dict:
    """
    Exact-Q verification of the alpha = 1 (theta = 1) 2x2 Schur-Wronskian Clausen identity:
      With f(z) := _2F_1(a-1, b-1; c; z) (matching Kaneko's PDE convention where c_Kan = c + 1),
        [ c / ((a - 1)(b - 1)) ] * [ z1 f'(z1) f(z2) - z2 f'(z2) f(z1) ] / (z1 - z2)
      evaluated on z1 = 1 - w, z2 = 1 - w^{-1} equals
        _4F_3(a, c+1-a, b, c+1-b; (c+1)/2, (c+2)/2, c; -(w-1)^2/(4w)).
    """
    def eval_2F1_and_deriv(a: Fraction, b: Fraction, c: Fraction, z: Fraction, deg: int) -> Tuple[Fraction, Fraction]:
        val = F(0)
        dval = F(0)
        for k in range(deg + 1):
            ck = q_div(poch(a, k) * poch(b, k), poch(c, k) * F(math.factorial(k)))
            val = val + ck * q_pow(z, k)
            if k >= 1:
                dval = dval + ck * F(k) * q_pow(z, k - 1)
        return val, dval

    checked = 0
    cases = [(5, 2, 2), (6, 2, 3), (6, 3, 3), (7, 2, 3), (7, 3, 4), (8, 3, 4), (8, 4, 4)]
    for m, r, s in cases:
        a, b, c = F(-r), F(-s), F(-m - 1)
        for w in (F(2), F(3), F(5, 2), F(7, 3)):
            z1 = F(1) - w
            z2 = F(1) - q_div(F(1), w)
            f1, df1 = eval_2F1_and_deriv(a - F(1), b - F(1), c, z1, r + 1)
            f2, df2 = eval_2F1_and_deriv(a - F(1), b - F(1), c, z2, r + 1)
            wronsk = q_div(c * (z1 * df1 * f2 - z2 * df2 * f1),
                           (a - F(1)) * (b - F(1)) * (z1 - z2))
            arg = q_div(-(w - F(1)) * (w - F(1)), F(4) * w)
            rhs = F(0)
            for n in range(r + 1):
                num = (poch(a, n) * poch(c + F(1) - a, n)
                       * poch(b, n) * poch(c + F(1) - b, n))
                den = (F(math.factorial(n)) * poch(q_div(c + F(1), F(2)), n)
                       * poch(q_div(c + F(2), F(2)), n) * poch(c, n))
                rhs = rhs + q_div(num, den) * q_pow(arg, n)
            assert wronsk == rhs, f"Wronskian Clausen mismatch at m={m},r={r},s={s},w={w}"
            checked += 1
    return {"id": "C14", "name": "alpha1_schur_wronskian_clausen", "status": "PASS",
            "evaluations_verified": checked}


def cert_C15_chebyshev_seed_and_turan_factors() -> Dict:
    """Exact-Q Chebyshev seed root count and strict Turan log-concavity of Factors A & B across d=2..20."""
    seed_checked = 0
    turan_checked = 0
    for d in range(2, 21):
        m = d // 2
        # Chebyshev seed f_0(t) = sum_{j=0}^m C(d, 2j) t^j has m simple strictly negative roots
        f0 = [F(math.comb(d, 2 * j)) for j in range(m + 1)]
        assert is_squarefree(f0)
        lo = -cauchy_upper_bound(f0) - F(1)
        assert sturm_count_open_interval(f0, lo, F(0)) == m
        seed_checked += 1

        # Factor A: alpha_j = d! / (d - j)!, strict Turan: alpha_j^2 > alpha_{j-1} alpha_{j+1}
        alpha = [Fraction(math.factorial(d), math.factorial(d - j)) for j in range(m + 1)]
        for j in range(1, m):
            assert alpha[j] * alpha[j] > alpha[j - 1] * alpha[j + 1]
            turan_checked += 1

        # Factor B: beta_j = j! / (2j)!, strict Turan: beta_j^2 > beta_{j-1} beta_{j+1}
        beta_seq = [Fraction(math.factorial(j), math.factorial(2 * j)) for j in range(m + 1)]
        for j in range(1, m):
            assert beta_seq[j] * beta_seq[j] > beta_seq[j - 1] * beta_seq[j + 1]
            turan_checked += 1

        # Verify product seed * Factor A * Factor B == r_d^{(inf)}(y) coefficients up to (-1)^j
        r_inf = dyson_kernel_poly_in_y(d, F(0))
        for j in range(m + 1):
            c_expected = f0[j] * alpha[j] * beta_seq[j]
            if (j % 2) == 1:
                c_expected = -c_expected
            assert r_inf[m - j] == c_expected

    return {"id": "C15", "name": "chebyshev_seed_and_turan_factors", "status": "PASS",
            "seeds_verified": seed_checked, "turan_inequalities_verified": turan_checked}


def cert_C16_ast_zero_float_audit() -> Dict:
    """AST self-audit proving 0 float literals, 0 float(), 0 /, 0 **, 0 limit_denominator."""
    src_path = Path(__file__).resolve()
    source = src_path.read_text(encoding="utf-8")
    tree = ast.parse(source)
    violations = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"float literal at line {node.lineno}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            violations.append(f"ast.Div at line {node.lineno}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            violations.append(f"ast.Pow at line {node.lineno}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                violations.append(f"float() call at line {node.lineno}")
            elif isinstance(node.func, ast.Attribute) and node.func.attr == "limit_denominator":
                violations.append(f"limit_denominator() at line {node.lineno}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in ("numpy", "scipy", "sympy", "mpmath", "decimal"):
                    violations.append(f"forbidden import {alias.name} at line {node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            if node.module in ("numpy", "scipy", "sympy", "mpmath", "decimal"):
                violations.append(f"forbidden from-import {node.module} at line {node.lineno}")
    assert len(violations) == 0, f"AST zero-float violations: {violations}"
    return {"id": "C16", "name": "ast_zero_float_self_audit", "status": "PASS",
            "violations": 0, "file_audited": src_path.name}


def run_all_certificates(out_dir: Path) -> Dict:
    out_dir.mkdir(parents=True, exist_ok=True)
    cert_fns = [
        cert_C01_clausen_kaneko_algebra,
        cert_C02_r2_vandermonde_vs_4F3,
        cert_C03_r3_vandermonde_vs_4F3,
        cert_C04_kaneko_pde_verification,
        cert_C05_symmetrized_projection_invariant,
        cert_C06_universal_all_beta_multiplier,
        cert_C07_euler_rolle_ladder,
        cert_C08_stieltjes_jacobi_crystallization,
        cert_C09_symmetric_double_root_collisions,
        cert_C10_sturm_Q_real_rooted_in_0_quarter,
        cert_C11_dyson_kernels_sturm_d2_to_20,
        cert_C12_quadruple_interlacing_d4_to_12,
        cert_C13_borcea_branden_2F2_symbol,
        cert_C14_alpha1_schur_wronskian_clausen,
        cert_C15_chebyshev_seed_and_turan_factors,
        cert_C16_ast_zero_float_audit,
    ]
    manifest_entries = []
    results = []
    for fn in cert_fns:
        res = fn()
        cid = res["id"]
        fname = f"{cid}_{res['name']}.json"
        fpath = out_dir.joinpath(fname)
        payload = json.dumps(res, indent=2, sort_keys=True) + "\n"
        fpath.write_text(payload, encoding="utf-8")
        sha = hashlib.sha256(payload.encode("utf-8")).hexdigest()
        manifest_entries.append({"id": cid, "file": fname, "sha256": sha, "status": res["status"]})
        results.append(res)
        print(f"[{cid}] {res['name']}: {res['status']}")

    manifest = {
        "schema": "exact-q-certificates-v1",
        "total_certificates": len(manifest_entries),
        "all_pass": all(e["status"] == "PASS" for e in manifest_entries),
        "certificates": manifest_entries,
    }
    mpath = out_dir.joinpath("MANIFEST.json")
    mpath.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"ALL {len(results)}/16 CERTIFICATES PASSED -> {mpath}")
    return manifest


if __name__ == "__main__":
    repo_root = Path(__file__).resolve().parent.parent
    run_all_certificates(repo_root.joinpath("certificates"))
