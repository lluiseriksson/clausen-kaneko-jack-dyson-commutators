"""
Adversarial & Regression Exact-Q Test Suite for:
  "The Four-Parameter Clausen-Kaneko-Jack Quadratic Transformation,
   Universal All-Beta Jacobi-Selberg Commutator Factorization, Stieltjes-Jacobi
   Crystallization, and All-Dimension Polya-Schur Real-Rootedness of Dyson Kernels"
"""

import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "python"))

import verify_zero_float as vzf  # noqa: E402


# =============================================================================
# 1. All 16 Canonical Certificates + Manifest Integrity
# =============================================================================

def test_run_all_16_certificates_and_manifest(tmp_path):
    manifest = vzf.run_all_certificates(tmp_path)
    assert manifest["total_certificates"] == 16
    assert manifest["all_pass"] is True
    for entry in manifest["certificates"]:
        p = tmp_path / entry["file"]
        assert p.exists()
        actual = hashlib.sha256(p.read_bytes()).hexdigest()
        assert actual == entry["sha256"]


def test_repo_certificates_manifest_matches_disk():
    cert_dir = REPO_ROOT / "certificates"
    manifest_path = cert_dir / "MANIFEST.json"
    if not manifest_path.exists():
        vzf.run_all_certificates(cert_dir)
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    assert manifest["total_certificates"] == 16
    assert manifest["all_pass"] is True
    for entry in manifest["certificates"]:
        fpath = cert_dir / entry["file"]
        assert fpath.exists()
        assert hashlib.sha256(fpath.read_bytes()).hexdigest() == entry["sha256"]


def test_ast_zero_float_self_audit_clean():
    res = vzf.cert_C16_ast_zero_float_audit()
    assert res["status"] == "PASS"
    assert res["violations"] == 0


# =============================================================================
# 2. Clausen-Kaneko-Jack Theorem 1 Adversarial Edge Cases
# =============================================================================

@pytest.mark.parametrize("m,s,beta", [
    (4, 2, 2), (4, 2, 4), (4, 2, 6), (4, 2, 8),
    (5, 2, 2), (5, 2, 4), (5, 3, 6),
    (6, 2, 2), (6, 3, 4), (6, 3, 8),
    (7, 3, 2), (7, 4, 4), (8, 4, 6),
])
def test_r2_vandermonde_exact_match(m, s, beta):
    th = Fraction(2, beta)
    assert vzf.exact_selberg_expectation_r2(m, s, beta) == vzf.Q_4F3_poly(m, 2, s, th)


@pytest.mark.parametrize("m,s,beta", [
    (6, 3, 2), (6, 3, 4), (6, 3, 6),
    (7, 3, 2), (7, 3, 4), (7, 4, 6),
    (8, 3, 2), (8, 4, 4),
])
def test_r3_vandermonde_exact_match(m, s, beta):
    th = Fraction(2, beta)
    assert vzf.exact_selberg_expectation_r3(m, s, beta) == vzf.Q_4F3_poly(m, 3, s, th)


@pytest.mark.parametrize("m,r,s", [
    (6, 2, 3), (8, 2, 3), (8, 2, 5), (10, 2, 3),
])
def test_beta1_debruijn_pfaffian_matches_4F3(m, r, s):
    assert vzf.exact_debruijn_beta1_Q_even_r(m, r, s) == vzf.Q_4F3_poly(m, r, s, Fraction(2))


@pytest.mark.parametrize("m,r,s", [
    (5, 2, 2), (6, 2, 3), (6, 3, 3), (7, 3, 3), (8, 3, 4),
])
def test_beta4_confluent_pfaffian_matches_4F3(m, r, s):
    assert vzf.exact_debruijn_beta4_Q(m, r, s) == vzf.Q_4F3_poly(m, r, s, Fraction(1, 2))


def test_alpha1_schur_wronskian_clausen_all_cases():
    res = vzf.cert_C14_alpha1_schur_wronskian_clausen()
    assert res["status"] == "PASS"
    assert res["evaluations_verified"] == 28


# =============================================================================
# 3. Stieltjes-Jacobi Crystallization & Double-Root Bifurcation Tests
# =============================================================================

@pytest.mark.parametrize("m,r,s,expect_squarefree", [
    (4, 2, 2, False),  # m == 2*s (Legendre P_2) -> double root (y - 1/6)^2
    (5, 2, 2, True),   # m != 2*s -> strictly simple roots
    (5, 2, 3, True),   # r + s == m but m != 2*s (alpha=1, beta=0) -> strictly simple roots!
    (6, 2, 3, False),  # r + s < m yet m == 2*s (Gegenbauer P_2^{(1,1)}) -> double root (y - 1/5)^2!
    (6, 3, 3, False),  # m == 2*s (Legendre P_3) -> (y-1/4)(y-1/10)^2
    (7, 3, 3, True),   # m != 2*s -> strictly simple roots
    (8, 4, 4, False),  # m == 2*s (Legendre P_4) -> (y^2 - 2/7 y + 1/70)^2
])
def test_stieltjes_crystallization_and_double_root_locus(m, r, s, expect_squarefree):
    P = vzf.jacobi_poly_on_01(r, s - r, m - r - s)
    Q_res = vzf.sylvester_resultant_folded_jacobi(P)
    Q_inf = vzf.Q_4F3_poly(m, r, s, Fraction(0))
    assert Q_res == Q_inf
    assert vzf.is_squarefree(Q_inf) == expect_squarefree


def test_asymmetric_r_plus_s_eq_m_is_squarefree_obstruction():
    """
    Sharp adversarial test: when r + s = m but r != s (e.g. m=5, r=2, s=3),
    Jacobi parameters are alpha = 1, beta = 0 (asymmetric!), so P_2^{(1,0)}(1-2t)
    does NOT have symmetric roots around t = 1/2, hence Q_{5,2,3}^{(inf)}(y) is SQUAREFREE!
    Double-root collision occurs iff s - r == m - r - s <=> m == 2*s (with r >= 2)!
    """
    Q = vzf.Q_4F3_poly(5, 2, 3, Fraction(0))
    assert vzf.is_squarefree(Q)
    assert vzf.sturm_count_open_interval(Q, Fraction(0), Fraction(1, 4)) == 2

    # Conversely, m = 2*s with r < s (e.g. m=6, r=2, s=3 -> alpha=1, beta=1, Gegenbauer C_2^{(3/2)}!)
    # HAS symmetric zeros around t = 1/2, hence Q_{6,2,3}^{(inf)}(y) MUST HAVE A DOUBLE ROOT!
    Q_geg = vzf.Q_4F3_poly(6, 2, 3, Fraction(0))
    assert not vzf.is_squarefree(Q_geg)
    # Check exact double root: P_2^{(1,1)}(u) = (3/2)(5 u^2 - 1)/2 -> u^2 = 1/5 -> y = (1 - 1/5)/4 = 1/5!
    # So Q_{6,2,3}^{(inf)}(y) = (y - 1/5)^2!
    assert Q_geg == [Fraction(1, 25), Fraction(-2, 5), Fraction(1)]


def test_stieltjes_double_root_exact_criterion_all_m_to_10():
    """Verify across all 4 <= m <= 10, 2 <= r <= s, r+s <= m:
    Q_{m,r,s}^{(inf)}(y) has a double root iff m == 2*s (Gegenbauer symmetry a == b)!"""
    for m in range(4, 11):
        for r in range(2, m // 2 + 1):
            for s in range(r, m - r + 1):
                Q_inf = vzf.Q_4F3_poly(m, r, s, Fraction(0))
                has_double = not vzf.is_squarefree(Q_inf)
                expected_double = (m == 2 * s)
                assert has_double == expected_double, (
                    f"Double-root criterion mismatch at m={m}, r={r}, s={s}: "
                    f"has_double={has_double}, m==2s is {expected_double}"
                )


# =============================================================================
# 4. Euler-Rolle Ladder, Strict Real-Rootedness & Quadruple Interlacing
# =============================================================================

@pytest.mark.parametrize("d", list(range(2, 21)))
def test_dyson_kernels_all_four_real_rooted(d):
    m = d // 2
    for th in (Fraction(2), Fraction(1), Fraction(1, 2), Fraction(0)):
        p = vzf.dyson_kernel_poly_in_y(d, th)
        assert vzf.is_squarefree(p)
        hi = vzf.cauchy_upper_bound(p) + Fraction(1)
        assert vzf.sturm_count_open_interval(p, Fraction(0), hi) == m


@pytest.mark.parametrize("d", [4, 6, 8, 10, 12])
def test_quadruple_interlacing_strict(d):
    pO = vzf.dyson_kernel_poly_in_y(d, Fraction(2))
    pU = vzf.dyson_kernel_poly_in_y(d, Fraction(1))
    pSp = vzf.dyson_kernel_poly_in_y(d, Fraction(1, 2))
    pInf = vzf.dyson_kernel_poly_in_y(d, Fraction(0))
    hi = max(vzf.cauchy_upper_bound(pO), vzf.cauchy_upper_bound(pU),
             vzf.cauchy_upper_bound(pSp), vzf.cauchy_upper_bound(pInf)) + Fraction(1)
    assert vzf.verify_strict_interlacing(pO, pU, Fraction(0), hi)
    assert vzf.verify_strict_interlacing(pU, pSp, Fraction(0), hi)
    assert vzf.verify_strict_interlacing(pSp, pInf, Fraction(0), hi)


@pytest.mark.parametrize("m,a,th", [
    (2, 2, Fraction(1, 2)), (3, 2, Fraction(1, 2)), (4, 3, Fraction(1, 2)),
    (5, 3, Fraction(3, 2)), (6, 4, Fraction(1, 2)), (7, 4, Fraction(5, 2)),
    (8, 5, Fraction(1, 2)),
])
def test_borcea_branden_2F2_real_rooted(m, a, th):
    p = vzf.two_f_two_symbol_poly(m, Fraction(a), th)
    assert vzf.is_squarefree(p)
    hi = vzf.cauchy_upper_bound(p) + Fraction(1)
    assert vzf.sturm_count_open_interval(p, Fraction(0), hi) == m


def test_negative_theta_adversarial_breakdown():
    """
    Adversarial boundary test: for theta < 0 (unphysical beta < 0),
    real-rootedness of _2F_2(-2, a + theta; a, a; y) MUST eventually fail!
    At a = 2, disc = 4(2+th)[(2+th)*5 - 4] < 0 when -2 < th < -6/5 (e.g. th = -3/2).
    """
    p = vzf.two_f_two_symbol_poly(2, Fraction(2), Fraction(-3, 2))
    # p(y) = 1 - (1/4) y + (1/144)... wait: 1 - 2*(1/2)/4 y + (1/2)*(3/2)/(4*9) y^2 = 1 - y/4 + y^2/48
    # disc = 1/16 - 4/48 = 1/16 - 1/12 = -1/48 < 0 -> 0 real roots!
    assert vzf.sturm_count_all_real(p) == 0


def test_euler_operator_resolves_gegenbauer_double_root_immediately():
    """
    At m=6, r=2, s=3, Q^{(inf)}(y) = (y - 1/5)^2 has a double root,
    but applying ANY theta > 0 splits it into 2 strictly distinct roots in (0, 1/4)!
    """
    Q_inf = vzf.Q_4F3_poly(6, 2, 3, Fraction(0))
    assert not vzf.is_squarefree(Q_inf)
    for th in (Fraction(1, 10), Fraction(1, 2), Fraction(1), Fraction(2)):
        Q = vzf.Q_4F3_poly(6, 2, 3, th)
        assert vzf.is_squarefree(Q)
        assert vzf.sturm_count_open_interval(Q, Fraction(0), Fraction(1, 4)) == 2


def test_odd_r_zero_root_is_simple_at_quarter_m17_r3_s12():
    """
    Sharp odd-r check: at (m=17, r=3, s=12), alpha=9, gamma=2,
    P_3^{(9,2)}(1 - 2t) vanishes at t = 1/2 (u = 0), so Res_u(P^{(9,2)}, P^{(2,9)}) = 0,
    yet y = 1/4 is a SIMPLE root and Q_{17,3,12}^{(inf)}(y) is SQUAREFREE!
    """
    P = vzf.jacobi_poly_on_01(3, 9, 2)
    assert vzf.poly_eval(P, Fraction(1, 2)) == 0
    Q_inf = vzf.Q_4F3_poly(17, 3, 12, Fraction(0))
    assert vzf.poly_eval(Q_inf, Fraction(1, 4)) == 0
    assert vzf.is_squarefree(Q_inf)

