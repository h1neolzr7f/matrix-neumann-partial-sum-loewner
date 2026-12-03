#!/usr/bin/env python3
"""Stage 1: Independent Pure-Stdlib Verifier for mo-281713.

Shares zero code with Lean 4. Performs:
1. Static Lean 4 kernel hygiene & declaration count audit (SHA-256, lines, bytes,
   zero forbidden tokens).
2. Independent complex Hermitian linear algebra (Jacobi Hermitian eigensolver,
   Cholesky PSD certificate, Gauss-Jordan Neumann inversion) in pure Python stdlib
   verifying:
   - Exact spectral identities for partialSum A t and totalSum A = (I - A)^{-1};
   - All four Loewner-order inequalities in partialSum_bounds;
   - Exact infimum attainment IsLeast (scales X Y) (gamma X Y);
   - Two-sided multiplicative comparison:
       (1 - ||A||^(t+1)) * gTop <= g <= gTop / (1 - ||B||^(t+1))
     across commuting, non-commuting real symmetric, non-commuting complex Hermitian,
     near-unit-norm, sharpness, and non-monotone gamma_t families in dimensions n = 2, 3, 4.
"""
from datetime import datetime, timezone
import hashlib
import json
import math
import os
import re
import sys
import time


# ---------------------------------------------------------------------------
# 1. Static Lean 4 Hygiene Audit
# ---------------------------------------------------------------------------

FORBIDDEN_TOKENS = [
    "sorry", "admit", "axiom", "native_decide", "unsafe",
    "extern", "implemented_by", "partial",
]


def strip_lean_comments(src: str) -> str:
    # Remove block comments /- ... -/ and line comments -- ...
    out = re.sub(r"/-.*?-/", "", src, flags=re.S)
    out = re.sub(r"--[^\n]*", "", out)
    return out


def audit_static_lean(proof_path: str, stmt_path: str) -> dict:
    raw_proof = open(proof_path, "rb").read()
    raw_stmt = open(stmt_path, "rb").read()
    proof_txt = raw_proof.decode("utf-8")
    stmt_txt = raw_stmt.decode("utf-8")

    clean_proof = strip_lean_comments(proof_txt)
    forbidden_hits = {}
    for tok in FORBIDDEN_TOKENS:
        hits = re.findall(rf"\b{re.escape(tok)}\b", clean_proof)
        if hits:
            forbidden_hits[tok] = len(hits)

    thm_re = re.compile(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_.']+)", re.M)
    def_re = re.compile(r"^\s*(?:private\s+|protected\s+)?(?:noncomputable\s+)?(?:def|abbrev|structure|inductive)\s+([A-Za-z0-9_.']+)", re.M)
    inst_re = re.compile(r"^\s*(?:private\s+|local\s+)?instance\b", re.M)

    proof_thms = thm_re.findall(clean_proof)
    proof_defs = def_re.findall(clean_proof)
    proof_insts = inst_re.findall(clean_proof)

    stmt_clean = strip_lean_comments(stmt_txt)
    stmt_defs = def_re.findall(stmt_clean)
    stmt_thms = thm_re.findall(stmt_clean)

    assert not forbidden_hits, f"Forbidden tokens found: {forbidden_hits}"
    assert "OMA.solution" in proof_thms, "Missing OMA.solution theorem"

    return {
        "proof_sha256": hashlib.sha256(raw_proof).hexdigest(),
        "statement_sha256": hashlib.sha256(raw_stmt).hexdigest(),
        "static_hygiene": {
            "lines": len(proof_txt.splitlines()),
            "bytes": len(raw_proof),
            "statement_lines": len(stmt_txt.splitlines()),
            "statement_bytes": len(raw_stmt),
            "theorem_and_lemma_count": len(proof_thms),
            "definition_and_structure_count": len(proof_defs),
            "instance_count": len(proof_insts),
            "statement_definition_count": len(stmt_defs),
            "statement_theorem_count": len(stmt_thms),
            "proof_declarations": proof_thms,
            "statement_declarations": stmt_defs + stmt_thms,
            "forbidden_tokens_found": forbidden_hits,
            "zero_forbidden_tokens": len(forbidden_hits) == 0,
        },
    }


# ---------------------------------------------------------------------------
# 2. Pure-Stdlib Complex Hermitian Matrix Engine
# ---------------------------------------------------------------------------

def mat_eye(n: int) -> list[list[complex]]:
    return [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]


def mat_zero(n: int) -> list[list[complex]]:
    return [[0j for _ in range(n)] for _ in range(n)]


def mat_add(A, B):
    n = len(A)
    return [[A[i][j] + B[i][j] for j in range(n)] for i in range(n)]


def mat_sub(A, B):
    n = len(A)
    return [[A[i][j] - B[i][j] for j in range(n)] for i in range(n)]


def mat_scale(c: complex, A):
    n = len(A)
    return [[c * A[i][j] for j in range(n)] for i in range(n)]


def mat_mul(A, B):
    n = len(A)
    C = mat_zero(n)
    for i in range(n):
        for k in range(n):
            aik = A[i][k]
            if aik != 0:
                for j in range(n):
                    C[i][j] += aik * B[k][j]
    return C


def mat_conj_T(A):
    n = len(A)
    return [[A[j][i].conjugate() for j in range(n)] for i in range(n)]


def mat_frob_norm(A) -> float:
    return math.sqrt(sum(abs(x) ** 2 for row in A for x in row))


def is_hermitian(A, tol: float = 1e-11) -> bool:
    return mat_frob_norm(mat_sub(A, mat_conj_T(A))) <= tol


def mat_inv(A):
    """Gauss-Jordan inversion with partial pivoting over C."""
    n = len(A)
    M = [list(A[i]) + [1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        assert abs(M[piv][col]) > 1e-14, "Singular matrix in mat_inv"
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        inv_p = 1.0 / M[col][col]
        for j in range(2 * n):
            M[col][j] *= inv_p
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                for j in range(2 * n):
                    M[r][j] -= f * M[col][j]
    return [row[n:] for row in M]


def cholesky_pd(A, tol: float = 1e-13):
    """Complex Cholesky M = L L* for Hermitian positive definite M.
    Returns L if M is strictly positive definite, else None."""
    n = len(A)
    L = mat_zero(n)
    for i in range(n):
        for j in range(i + 1):
            s = A[i][j] - sum(L[i][k] * L[j][k].conjugate() for k in range(j))
            if i == j:
                if s.real <= tol or abs(s.imag) > 1e-8:
                    return None
                L[i][i] = complex(math.sqrt(s.real), 0.0)
            else:
                L[i][j] = s / L[j][j]
    return L


def hermitian_eigenvalues(A, max_sweeps: int = 80, tol: float = 1e-14) -> list[float]:
    """Complex Hermitian Jacobi eigensolver returning sorted real eigenvalues."""
    n = len(A)
    M = [[complex(A[i][j]) for j in range(n)] for i in range(n)]
    # Symmetrize Hermitian part explicitly
    for i in range(n):
        M[i][i] = complex(M[i][i].real, 0.0)
        for j in range(i + 1, n):
            avg = 0.5 * (M[i][j] + M[j][i].conjugate())
            M[i][j] = avg
            M[j][i] = avg.conjugate()

    for _ in range(max_sweeps):
        off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                off = max(off, abs(M[p][q]))
        if off < tol:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = M[p][q]
                mag = abs(apq)
                if mag < tol:
                    continue
                # Phase factor u = apq / |apq| so that u^* * apq = |apq| (real)
                u = apq / mag
                # Transform to real 2x2 Hermitian subproblem [[app, mag], [mag, aqq]]
                app = M[p][p].real
                aqq = M[q][q].real
                tau = (aqq - app) / (2.0 * mag)
                if tau >= 0.0:
                    t = 1.0 / (tau + math.sqrt(1.0 + tau * tau))
                else:
                    t = -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                # Unitary Givens G on (p, q):
                # G = [[c, s*u], [-s*u^*, c]] so G^* M G eliminates (p, q)
                su = s * u
                su_conj = s * u.conjugate()
                # Left multiply by G^*:
                # row_p' = c * row_p - s * u * row_q  (Wait: (G^*)_{pp}=c, (G^*)_{pq}=-s*u; (G^*)_{qp}=s*u^*, (G^*)_{qq}=c)
                # Let's check: (G^* M G)_{pq} = [c, -s*u] [[app, mag*u], [mag*u^*, aqq]] [s*u, c]^T
                # Wait: (c*app - s*mag) * s*u + (c*mag*u - s*u*aqq) * c = u * [c*s*(app - aqq) + (c^2 - s^2)*mag]
                # Since (aqq - app)/(2*mag) = tau = (1 - t^2)/(2t) = (c^2 - s^2)/(2cs),
                # we have (c^2 - s^2)*mag = c*s*(aqq - app), so bracket = 0! Exact!
                for j in range(n):
                    mpj = M[p][j]
                    mqj = M[q][j]
                    M[p][j] = c * mpj - su * mqj
                    M[q][j] = su_conj * mpj + c * mqj
                # Right multiply by G:
                for i in range(n):
                    mip = M[i][p]
                    miq = M[i][q]
                    M[i][p] = c * mip - su_conj * miq
                    M[i][q] = su * mip + c * miq
                M[p][q] = 0j
                M[q][p] = 0j
                M[p][p] = complex(M[p][p].real, 0.0)
                M[q][q] = complex(M[q][q].real, 0.0)

    eigs = sorted(M[i][i].real for i in range(n))
    return eigs


def psd_check(M, tol: float = 1e-10) -> bool:
    if not is_hermitian(M, tol=1e-9):
        return False
    return hermitian_eigenvalues(M)[0] >= -tol


def partial_sum_mat(A, t: int):
    n = len(A)
    acc = mat_eye(n)
    cur = mat_eye(n)
    for _ in range(t):
        cur = mat_mul(cur, A)
        acc = mat_add(acc, cur)
    return acc


def total_sum_mat(A):
    n = len(A)
    return mat_inv(mat_sub(mat_eye(n), A))


def exact_gamma(X, Y) -> tuple[float, float]:
    """Compute exact gamma(X, Y) = max(1, lambda_max(Y^{-1/2} X Y^{-1/2}))
    via Cholesky Y = L L* and Hermitian Jacobi eigenvalues of L^{-1} X (L^*)^{-1}."""
    L = cholesky_pd(Y)
    assert L is not None, "Y must be strictly positive definite"
    Linv = mat_inv(L)
    M = mat_mul(mat_mul(Linv, X), mat_conj_T(Linv))
    lmax = hermitian_eigenvalues(M)[-1]
    return max(1.0, lmax), lmax


def build_hermitian_from_eigs(U, eigs: list[float]):
    """Construct U diag(eigs) U^*."""
    n = len(eigs)
    D = [[complex(eigs[i], 0.0) if i == j else 0j for j in range(n)] for i in range(n)]
    return mat_mul(mat_mul(U, D), mat_conj_T(U))


def rot2(theta: float, phi: float = 0.0):
    """2x2 complex unitary matrix."""
    c, s = math.cos(theta), math.sin(theta)
    ep = complex(math.cos(phi), math.sin(phi))
    em = ep.conjugate()
    return [[complex(c, 0.0), s * ep], [-s * em, complex(c, 0.0)]]


def embed_givens(n: int, p: int, q: int, theta: float, phi: float = 0.0):
    U = mat_eye(n)
    R = rot2(theta, phi)
    U[p][p], U[p][q] = R[0][0], R[0][1]
    U[q][p], U[q][q] = R[1][0], R[1][1]
    return U


def build_unitary(n: int, angles: list[tuple[int, int, float, float]]):
    U = mat_eye(n)
    for p, q, th, ph in angles:
        U = mat_mul(U, embed_givens(n, p, q, th, ph))
    return U


def build_test_suite() -> list[dict]:
    """Construct diverse commuting, non-commuting real, complex Hermitian,
    sharpness, hypothesis-redundant, and non-monotone gamma_t matrix pairs."""
    suite = []

    # 1. Commuting 2x2 diagonal (strictly inside (0,1))
    suite.append({
        "name": "commuting_2x2_diag",
        "category": "commuting_diagonal",
        "dim": 2,
        "A": build_hermitian_from_eigs(mat_eye(2), [0.30, 0.70]),
        "B": build_hermitian_from_eigs(mat_eye(2), [0.25, 0.65]),
    })

    # 2. Sharpness lower-bound saturation (A = a I, B = b I with a > b)
    # Here g_t = (1-a^{t+1})/(1-a) * (1-b)/(1-b^{t+1}) = (1-a^{t+1})/(1-b^{t+1}) * g_inf
    # When b = 0, B = 0, so (1 - ||A||^{t+1}) * g_inf == g_t EXACTLY!
    suite.append({
        "name": "sharp_lower_2x2_B_zero",
        "category": "sharpness_boundary",
        "dim": 2,
        "A": build_hermitian_from_eigs(mat_eye(2), [0.40, 0.80]),
        "B": mat_zero(2),
    })

    # 3. Sharpness upper-bound saturation (A = 0, B != 0 -> g_inf = 1, g_t = 1;
    #    better: rank-1/diagonal where top eigenvalue of A is small and B is large)
    suite.append({
        "name": "sharp_upper_2x2_near_tight",
        "category": "sharpness_boundary",
        "dim": 2,
        "A": build_hermitian_from_eigs(mat_eye(2), [0.00, 0.10]),
        "B": build_hermitian_from_eigs(mat_eye(2), [0.85, 0.00]),
    })

    # 4. Non-commuting real symmetric 2x2
    U2_r = build_unitary(2, [(0, 1, 0.55, 0.0)])
    V2_r = build_unitary(2, [(0, 1, 1.10, 0.0)])
    suite.append({
        "name": "noncommuting_real_2x2",
        "category": "noncommuting_real",
        "dim": 2,
        "A": build_hermitian_from_eigs(U2_r, [0.20, 0.75]),
        "B": build_hermitian_from_eigs(V2_r, [0.15, 0.68]),
    })

    # 5. Non-commuting genuinely complex Hermitian 2x2
    U2_c = build_unitary(2, [(0, 1, 0.65, 0.90)])
    V2_c = build_unitary(2, [(0, 1, 0.25, -0.70)])
    suite.append({
        "name": "noncommuting_complex_2x2",
        "category": "noncommuting_complex",
        "dim": 2,
        "A": build_hermitian_from_eigs(U2_c, [0.15, 0.82]),
        "B": build_hermitian_from_eigs(V2_c, [0.20, 0.76]),
    })

    # 6. Non-commuting complex Hermitian 3x3
    U3_c = build_unitary(3, [(0, 1, 0.40, 0.50), (1, 2, 0.70, -0.80), (0, 2, 0.30, 1.10)])
    V3_c = build_unitary(3, [(0, 1, 0.60, -0.40), (1, 2, 0.35, 0.90), (0, 2, 0.50, -0.30)])
    suite.append({
        "name": "noncommuting_complex_3x3",
        "category": "noncommuting_complex",
        "dim": 3,
        "A": build_hermitian_from_eigs(U3_c, [0.10, 0.52, 0.80]),
        "B": build_hermitian_from_eigs(V3_c, [0.18, 0.48, 0.75]),
    })

    # 7. Exact rational Pythagorean 9-40-41 non-commuting 2x2 real symmetric pair
    #    exhibiting STRICT NON-MONOTONICITY of gamma_t (overshoots gamma_inf!) with eps < 1.
    U_pyth = [[complex(40.0 / 41.0, 0.0), complex(9.0 / 41.0, 0.0)],
              [complex(-9.0 / 41.0, 0.0), complex(40.0 / 41.0, 0.0)]]
    suite.append({
        "name": "nonmonotone_rational_2x2",
        "category": "nonmonotone_2x2",
        "dim": 2,
        "A": build_hermitian_from_eigs(U_pyth, [0.15, 0.70]),
        "B": build_hermitian_from_eigs(mat_eye(2), [0.20, 0.80]),
    })

    # 8. Non-commuting complex Hermitian 4x4 with verified epsilon-proximity < 1
    U4_c1 = build_unitary(4, [(0, 1, 0.48, 0.60), (1, 2, 0.52, -0.75), (2, 3, 0.61, 0.40), (0, 3, 0.29, -1.05)])
    U4_c2 = build_unitary(4, [(0, 1, 0.58, 0.45), (1, 2, 0.44, -0.60), (2, 3, 0.53, 0.55), (0, 3, 0.36, -0.90)])
    suite.append({
        "name": "noncommuting_complex_4x4_eps_close",
        "category": "noncommuting_complex_eps_close",
        "dim": 4,
        "A": build_hermitian_from_eigs(U4_c1, [0.15, 0.42, 0.65, 0.82]),
        "B": build_hermitian_from_eigs(U4_c2, [0.18, 0.40, 0.62, 0.80]),
    })

    # 9. Fully coupled non-commuting complex Hermitian 4x4 exhibiting STRICT NON-MONOTONICITY
    #    with eps < 1 (reproducing Daniel86's 4x4 numerical observation in full complex setting).
    #    Embed Pythagorean 2x2 block + secondary 2x2 complex block, then mix via 4x4 complex unitary W.
    W4 = build_unitary(4, [(0, 2, 0.55, 0.80), (1, 3, 0.45, -0.65), (0, 3, 0.35, 1.10), (1, 2, 0.40, -0.50)])
    A4_blk = mat_zero(4)
    B4_blk = mat_zero(4)
    A2_p = build_hermitian_from_eigs(U_pyth, [0.25, 0.78])
    B2_p = build_hermitian_from_eigs(mat_eye(2), [0.30, 0.85])
    U2_sub = build_unitary(2, [(0, 1, 0.20, 0.75)])
    A2_s = build_hermitian_from_eigs(U2_sub, [0.10, 0.45])
    B2_s = build_hermitian_from_eigs(mat_eye(2), [0.12, 0.48])
    for i in range(2):
        for j in range(2):
            A4_blk[i][j] = A2_p[i][j]
            B4_blk[i][j] = B2_p[i][j]
            A4_blk[i + 2][j + 2] = A2_s[i][j]
            B4_blk[i + 2][j + 2] = B2_s[i][j]
    suite.append({
        "name": "nonmonotone_complex_4x4",
        "category": "nonmonotone_complex_4x4",
        "dim": 4,
        "A": mat_mul(mat_mul(W4, A4_blk), mat_conj_T(W4)),
        "B": mat_mul(mat_mul(W4, B4_blk), mat_conj_T(W4)),
    })

    # 10. High-norm near-boundary complex Hermitian 3x3 (||A|| = 0.92, ||B|| = 0.94)
    U3_hi = build_unitary(3, [(0, 1, 0.50, 1.20), (1, 2, 0.40, -0.50)])
    V3_hi = build_unitary(3, [(0, 1, 0.30, -0.90), (0, 2, 0.60, 0.80)])
    suite.append({
        "name": "high_norm_complex_3x3",
        "category": "high_norm_regime",
        "dim": 3,
        "A": build_hermitian_from_eigs(U3_hi, [0.20, 0.65, 0.92]),
        "B": build_hermitian_from_eigs(V3_hi, [0.15, 0.70, 0.94]),
    })

    # 11. Commuting 3x3 with strongly violated epsilon-proximity (hypothesis redundancy test)
    suite.append({
        "name": "hypothesis_redundant_3x3",
        "category": "hypothesis_redundancy",
        "dim": 3,
        "A": build_hermitian_from_eigs(U3_c, [0.02, 0.10, 0.85]),
        "B": build_hermitian_from_eigs(V3_c, [0.85, 0.05, 0.01]),
    })

    # 12. Real symmetric 4x4 with small eps < 1 AND non-monotone gamma_t
    #     Construct B first, then A = B + delta where (I-A) is within (1 +/- eps)(I-B)
    U4_d = build_unitary(4, [(0, 1, 0.45, 0.0), (1, 2, 0.70, 0.0), (2, 3, 0.55, 0.0), (0, 3, 0.35, 0.0)])
    B_base = build_hermitian_from_eigs(mat_eye(4), [0.12, 0.48, 0.72, 0.86])
    # Slightly rotate B_base's eigenvalues to form A
    U4_s = build_unitary(4, [(0, 1, 0.18, 0.0), (1, 2, 0.22, 0.0), (2, 3, 0.25, 0.0)])
    A_close = build_hermitian_from_eigs(U4_s, [0.15, 0.52, 0.74, 0.85])
    suite.append({
        "name": "eps_close_noncommuting_4x4",
        "category": "eps_close_4x4",
        "dim": 4,
        "A": A_close,
        "B": B_base,
    })

    return suite


def compute_min_eps(A, B) -> float:
    """Minimal eps >= 0 such that (1-eps)(I-B) <= I-A <= (1+eps)(I-B)."""
    n = len(A)
    IA = mat_sub(mat_eye(n), A)
    IB = mat_sub(mat_eye(n), B)
    L = cholesky_pd(IB)
    Linv = mat_inv(L)
    M = mat_mul(mat_mul(Linv, IA), mat_conj_T(Linv))
    eigs = hermitian_eigenvalues(M)
    # 1 - eps <= eigs[0] and eigs[-1] <= 1 + eps => eps = max(1 - eigs[0], eigs[-1] - 1, 0)
    return max(0.0, 1.0 - eigs[0], eigs[-1] - 1.0)


def verify_loewner_suite() -> dict:
    t0 = time.perf_counter()
    suite = build_test_suite()
    horizons = [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20]

    total_pair_horizon_checks = 0
    total_partial_bounds_checks = 0
    total_cholesky_certs = 0
    max_spectral_identity_err = 0.0
    max_lower_violation = 0.0
    max_upper_violation = 0.0
    nonmonotone_cases = []
    case_summaries = []

    for case in suite:
        A = case["A"]
        B = case["B"]
        n = case["dim"]
        assert is_hermitian(A) and is_hermitian(B)
        eA = hermitian_eigenvalues(A)
        eB = hermitian_eigenvalues(B)
        assert eA[0] >= -1e-12 and eA[-1] < 1.0
        assert eB[0] >= -1e-12 and eB[-1] < 1.0
        normA = max(0.0, eA[-1])
        normB = max(0.0, eB[-1])
        comm_norm = mat_frob_norm(mat_sub(mat_mul(A, B), mat_mul(B, A)))
        imag_norm = math.sqrt(
            sum(x.imag ** 2 for row in A for x in row) +
            sum(x.imag ** 2 for row in B for x in row)
        )
        min_eps = compute_min_eps(A, B)

        Atot = total_sum_mat(A)
        Btot = total_sum_mat(B)
        gTop, lmax_tot = exact_gamma(Atot, Btot)

        # Verify IsLeast for totalSum via Cholesky
        assert cholesky_pd(mat_sub(mat_scale(gTop + 1e-10, Btot), Atot)) is not None
        total_cholesky_certs += 1
        if gTop > 1.0 + 1e-9:
            assert cholesky_pd(mat_sub(mat_scale(gTop - 1e-7, Btot), Atot)) is None
            total_cholesky_certs += 1

        # If eps < 1, also verify classic operator-antitonicity bound gTop <= 1/(1-eps)
        if min_eps < 1.0 - 1e-12:
            assert gTop <= 1.0 / (1.0 - min_eps) + 1e-10

        g_traj = []
        lo_traj = []
        hi_traj = []
        min_lo_margin = float("inf")
        min_hi_margin = float("inf")

        for t in horizons:
            Ap = partial_sum_mat(A, t)
            Bp = partial_sum_mat(B, t)

            # Verify algebraic identity A_t = (I - A^{t+1})(I - A)^{-1}
            Apow = mat_eye(n)
            for _ in range(t + 1):
                Apow = mat_mul(Apow, A)
            err = mat_frob_norm(mat_sub(Ap, mat_mul(mat_sub(mat_eye(n), Apow), Atot)))
            max_spectral_identity_err = max(max_spectral_identity_err, err)
            assert err < 1e-10

            # Verify all 4 inequalities of partialSum_bounds for both A and B
            for M, Mp, Mtot, nM in ((A, Ap, Atot, normA), (B, Bp, Btot, normB)):
                assert psd_check(mat_sub(Mp, mat_eye(n)))                         # 1 <= partialSum
                assert psd_check(mat_sub(Mtot, Mp))                               # partialSum <= totalSum
                assert psd_check(mat_sub(Mp, mat_scale(1.0 - nM ** (t + 1), Mtot)))  # (1-||M||^{t+1}) totalSum <= partialSum
                assert psd_check(mat_sub(mat_scale(1.0 / (1.0 - nM), mat_eye(n)), Mtot))  # totalSum <= (1-||M||)^{-1} I
                total_partial_bounds_checks += 4

            g, _ = exact_gamma(Ap, Bp)

            # Verify IsLeast for partialSum via Cholesky
            assert cholesky_pd(mat_sub(mat_scale(g + 1e-10, Bp), Ap)) is not None
            total_cholesky_certs += 1
            if g > 1.0 + 1e-9:
                assert cholesky_pd(mat_sub(mat_scale(g - 1e-7, Bp), Ap)) is None
                total_cholesky_certs += 1

            lo = (1.0 - normA ** (t + 1)) * gTop
            hi = gTop / (1.0 - normB ** (t + 1))
            lo_margin = g - lo
            hi_margin = hi - g
            min_lo_margin = min(min_lo_margin, lo_margin)
            min_hi_margin = min(min_hi_margin, hi_margin)
            max_lower_violation = max(max_lower_violation, -lo_margin)
            max_upper_violation = max(max_upper_violation, -hi_margin)
            assert lo_margin >= -1e-10, f"Lower bound failed on {case['name']} t={t}: {g} < {lo}"
            assert hi_margin >= -1e-10, f"Upper bound failed on {case['name']} t={t}: {g} > {hi}"
            total_pair_horizon_checks += 1

            g_traj.append(round(g, 8))
            lo_traj.append(round(lo, 8))
            hi_traj.append(round(hi, 8))

        # Check monotonicity of g_t along horizons
        diffs = [g_traj[i + 1] - g_traj[i] for i in range(len(g_traj) - 1)]
        has_inc = any(d > 1e-7 for d in diffs)
        has_dec = any(d < -1e-7 for d in diffs)
        is_nonmonotone = has_inc and has_dec
        if is_nonmonotone:
            nonmonotone_cases.append(case["name"])

        case_summaries.append({
            "name": case["name"],
            "category": case["category"],
            "dim": n,
            "norm_A": round(normA, 6),
            "norm_B": round(normB, 6),
            "commutator_frob_norm": round(comm_norm, 6),
            "imaginary_part_norm": round(imag_norm, 6),
            "min_epsilon": round(min_eps, 6),
            "satisfies_eps_lt_1": min_eps < 1.0,
            "gamma_inf": round(gTop, 8),
            "gamma_t_nonmonotone": is_nonmonotone,
            "min_lower_margin": round(min_lo_margin, 10),
            "min_upper_margin": round(min_hi_margin, 10),
            "horizons": horizons,
            "gamma_t": g_traj,
            "lower_bound": lo_traj,
            "upper_bound": hi_traj,
        })

    elapsed = round(time.perf_counter() - t0, 4)
    return {
        "matrix_pairs_tested": len(suite),
        "horizons_per_pair": len(horizons),
        "total_pair_horizon_checks": total_pair_horizon_checks,
        "total_partial_bounds_loewner_checks": total_partial_bounds_checks,
        "total_cholesky_is_least_certificates": total_cholesky_certs,
        "max_neumann_identity_frob_error": float(f"{max_spectral_identity_err:.3e}"),
        "max_lower_bound_violation": float(f"{max_lower_violation:.3e}"),
        "max_upper_bound_violation": float(f"{max_upper_violation:.3e}"),
        "nonmonotone_gamma_cases_found": nonmonotone_cases,
        "nonmonotone_case_count": len(nonmonotone_cases),
        "all_checks_passed": True,
        "elapsed_seconds": elapsed,
        "cases": case_summaries,
    }


def main():
    if len(sys.argv) < 4:
        print("Usage: 01_verify_artifact.py <proof.lean> <statement.lean> <out.json>", file=sys.stderr)
        sys.exit(2)
    proof_path, stmt_path, out_path = sys.argv[1], sys.argv[2], sys.argv[3]
    t_start = time.perf_counter()
    static_res = audit_static_lean(proof_path, stmt_path)
    loewner_res = verify_loewner_suite()
    total_elapsed = round(time.perf_counter() - t_start, 4)

    report = {
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "problem_id": "mo-281713",
        "proof_file": os.path.basename(proof_path),
        "statement_file": os.path.basename(stmt_path),
        "proof_sha256": static_res["proof_sha256"],
        "statement_sha256": static_res["statement_sha256"],
        "static_hygiene": static_res["static_hygiene"],
        "loewner_numerical_verification": loewner_res,
        "total_elapsed_seconds": total_elapsed,
        "verdict": "PASS",
    }
    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(json.dumps({
        "verdict": report["verdict"],
        "proof_sha256": report["proof_sha256"],
        "statement_sha256": report["statement_sha256"],
        "lines": report["static_hygiene"]["lines"],
        "bytes": report["static_hygiene"]["bytes"],
        "theorem_and_lemma_count": report["static_hygiene"]["theorem_and_lemma_count"],
        "matrix_pairs_tested": loewner_res["matrix_pairs_tested"],
        "total_pair_horizon_checks": loewner_res["total_pair_horizon_checks"],
        "total_partial_bounds_loewner_checks": loewner_res["total_partial_bounds_loewner_checks"],
        "total_cholesky_is_least_certificates": loewner_res["total_cholesky_is_least_certificates"],
        "nonmonotone_gamma_cases_found": loewner_res["nonmonotone_gamma_cases_found"],
        "total_elapsed_seconds": total_elapsed,
    }, indent=2))


if __name__ == "__main__":
    main()
