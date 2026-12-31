"""Pure-Python (NumPy/SymPy/mpmath, zero SciPy) verification for the 1D Kronig-Penney
signed finite-cluster inertia theorem across all spectral gaps m >= 1.
"""
import sys
import numpy as np
import sympy as sp
import mpmath as mp

mp.mp.dps = 50


def sympy_identities():
    print("=== 1. SYMPY EXACT ALGEBRAIC IDENTITIES ===")
    h, d1, d2, d3 = sp.symbols("h d1 d2 d3", positive=True)
    x1, x2, x3, x4 = sp.symbols("x1 x2 x3 x4", real=True)
    r1, r2, r3 = sp.exp(-h * d1), sp.exp(-h * d2), sp.exp(-h * d3)

    # K = 4 exponential matrix E_h and explicit tridiagonal inverse B_h
    sites = [sp.Integer(0), d1, d1 + d2, d1 + d2 + d3]
    E4 = sp.Matrix(4, 4, lambda i, j: sp.exp(-h * sp.Abs(sites[i] - sites[j])))
    # Substitute Abs using ordering
    E4_ord = sp.Matrix(4, 4, lambda i, j: sp.exp(-h * (sites[j] - sites[i]) if i <= j else -h * (sites[i] - sites[j])))
    xs = sp.Matrix([x1, x2, x3, x4])
    quad4 = (
        x1**2
        + (x2 - r1 * x1) ** 2 / (1 - r1**2)
        + (x3 - r2 * x2) ** 2 / (1 - r2**2)
        + (x4 - r3 * x3) ** 2 / (1 - r3**2)
    )
    B4 = sp.hessian(quad4, [x1, x2, x3, x4]) / 2
    prod4 = sp.simplify(B4 * E4_ord)
    assert prod4 == sp.eye(4), f"K=4 inverse failed: {prod4}"

    # Verify limit as h -> 0+ of 2*sinh(h)*B4 equals L4
    L4 = sp.Matrix.zeros(4, 4)
    ds = [d1, d2, d3]
    for i in range(3):
        g = 1 / ds[i]
        L4[i, i] += g
        L4[i + 1, i + 1] += g
        L4[i, i + 1] -= g
        L4[i + 1, i] -= g
    lim4 = sp.Matrix(4, 4, lambda i, j: sp.limit(2 * sp.sinh(h) * B4[i, j], h, 0, "+"))
    assert sp.simplify(lim4 - L4) == sp.zeros(4, 4), f"K=4 limit failed: {lim4}"

    # Verify gap stiffness identity c_m = k/|sin k| = k^2/alpha + alpha/4
    k, alpha, u = sp.symbols("k alpha u", positive=True)
    # 2*cos_sgn + alpha*u/k = 2 => cos_sgn = 1 - alpha*u/(2*k), cos_sgn^2 + u^2 = 1
    rel = sp.expand((1 - alpha * u / (2 * k)) ** 2 + u**2 - 1)
    sol_u = sp.solve(rel, u)[0]
    cm_expr = sp.simplify(k / sol_u)
    assert sp.simplify(cm_expr - (k**2 / alpha + alpha / 4)) == 0
    print("SymPy K=4 inverse, h->0+ weighted path Laplacian limit, and c_m identity: EXACT ZERO RESIDUAL")


def mp_k_high(alpha_mp, m):
    low = m * mp.pi + mp.mpf("1e-30")
    high = (m + 1) * mp.pi - mp.mpf("1e-30")
    # Monotone bisection on Phi_m(k) = 2*k*sin((k - m*pi)/2) - alpha*cos((k - m*pi)/2)
    a, b = low, high
    for _ in range(180):
        mid = (a + b) / 2
        th = (mid - m * mp.pi) / 2
        val = 2 * mid * mp.sin(th) - alpha_mp * mp.cos(th)
        if val < 0:
            a = mid
        else:
            b = mid
    return (a + b) / 2


def mp_R_inv_plus_beta(k_mp, alpha_mp, m, sites, betas_mp):
    sgn = -1 if (m % 2 == 1) else 1
    delta = 2 * mp.cos(k_mp) + alpha_mp * mp.sin(k_mp) / k_mp
    arg = mp.mpf("0.5") * sgn * delta
    assert arg > 1, f"k={k_mp} not inside gap m={m}: arg={arg}"
    h = mp.acosh(arg)
    K = len(sites)
    # Build R(k)^{-1} explicitly using tridiagonal quadratic form
    scale = 2 * k_mp * mp.sinh(h) / abs(mp.sin(k_mp))
    A = mp.zeros(K, K)
    for i in range(K):
        A[i, i] = betas_mp[i]
    A[0, 0] += scale
    for i in range(K - 1):
        d = sites[i + 1] - sites[i]
        rho = mp.exp(-h * d)
        w = scale / (1 - rho * rho)
        # Subtract scale*x_i^2? Wait: at i=0, quadratic form has x_1^2 + (x_2 - rho_1 x_1)^2/(1-rho_1^2)
        # Wait: (x_{i+1} - rho_i x_i)^2/(1 - rho_i^2) contributes:
        #   rho_i^2/(1 - rho_i^2) to (i,i), 1/(1 - rho_i^2) to (i+1,i+1), -rho_i/(1 - rho_i^2) to off-diagonals!
        A[i, i] += rho * rho * w
        A[i + 1, i + 1] += w
        A[i, i + 1] -= rho * w
        A[i + 1, i] -= rho * w
    return A


def mp_sturm_neg_inertia(A, zero_tol="1e-46"):
    """Exact Sturm principal-minor sign change count for symmetric tridiagonal mpmath matrix A."""
    K = A.rows
    p = [mp.mpf(1), A[0, 0]]
    for i in range(1, K):
        b = A[i, i - 1]
        p.append(A[i, i] * p[-1] - (b * b) * p[-2])
    assert abs(p[K]) > mp.mpf(zero_tol), f"Det too close to zero: {p[K]}"
    neg = 0
    i = 0
    while i < K:
        if abs(p[i + 1]) > mp.mpf(zero_tol):
            if (p[i] > 0 and p[i + 1] < 0) or (p[i] < 0 and p[i + 1] > 0):
                neg += 1
            i += 1
        else:
            assert i + 2 <= K and ((p[i] > 0 and p[i + 2] < 0) or (p[i] < 0 and p[i + 2] > 0))
            neg += 1
            i += 2
    return neg


def find_all_gap_roots(alpha_mp, m, sites, betas_mp):
    """Locate and polish all zeros of det(R(k)^{-1} + diag(beta)) in (m*pi, k_high) to 45 digits."""
    K = len(sites)
    k_low = m * mp.pi
    k_high = mp_k_high(alpha_mp, m)
    c_m = k_high**2 / alpha_mp + alpha_mp / 4
    c_m_trig = k_high / abs(mp.sin(k_high))
    assert abs(c_m - c_m_trig) < mp.mpf("1e-44")

    # Build M_m = diag(beta) + c_m * L
    M_m = mp.zeros(K, K)
    for i in range(K):
        M_m[i, i] = betas_mp[i]
    for i in range(K - 1):
        g = c_m / (sites[i + 1] - sites[i])
        M_m[i, i] += g
        M_m[i + 1, i + 1] += g
        M_m[i, i + 1] -= g
        M_m[i + 1, i] -= g

    # Check inertia of M_m
    n_minus = mp_sturm_neg_inertia(M_m)

    # Verify R(k)^{-1} + diag(beta) near upper endpoint agrees and trace eigenvalues across gap
    A_end = mp_R_inv_plus_beta(k_high - mp.mpf("1e-18"), alpha_mp, m, sites, betas_mp)
    n_end = mp_sturm_neg_inertia(A_end)
    assert n_end == n_minus, f"Endpoint mismatch: {n_end} vs {n_minus}"

    # Grid scan of ordered eigenvalues of A(k) using NumPy on 250 points to bracket every root of each mu_j(k)
    ks_grid = np.linspace(float(k_low) + 1e-6, float(k_high) - 1e-10, 250)
    evals_grid = []
    for kf in ks_grid:
        A_mp = mp_R_inv_plus_beta(mp.mpf(float(kf)), alpha_mp, m, sites, betas_mp)
        A_np = np.array([[float(A_mp[r, c]) for c in range(K)] for r in range(K)])
        ev = np.linalg.eigvalsh(A_np)
        evals_grid.append(ev)
    evals_grid = np.array(evals_grid)

    # Verify strict eigenvalue decrease across grid for each branch j
    roots = []
    for j in range(K):
        diffs = np.diff(evals_grid[:, j])
        assert np.all(diffs < 0), f"Non-decreasing eigenvalue branch j={j}: max diff {np.max(diffs)}"
        for idx in range(len(ks_grid) - 1):
            if evals_grid[idx, j] > 0 and evals_grid[idx + 1, j] <= 0:
                # Polish root of det(A(k)) in [ks_grid[idx], ks_grid[idx+1]] using 50-digit bisection on mu_j(k)
                a = mp.mpf(float(ks_grid[idx]))
                b = mp.mpf(float(ks_grid[idx + 1]))
                for _ in range(160):
                    mid = (a + b) / 2
                    A_mid = mp_R_inv_plus_beta(mid, alpha_mp, m, sites, betas_mp)
                    # Count negative eigenvalues at mid: j-th branch is <= 0 iff neg_inertia >= j + 1
                    # (Handle exact zero gracefully via det)
                    det_mid = mp.det(A_mid)
                    if abs(det_mid) < mp.mpf("1e-40"):
                        a = b = mid
                        break
                    # Check sign of j-th eigenvalue via Sturm count:
                    # mu_j(mid) < 0 iff #neg(A_mid) >= j + 1
                    neg_mid = mp_sturm_neg_inertia(A_mid, zero_tol="1e-46")
                    if neg_mid >= j + 1:
                        b = mid
                    else:
                        a = mid
                k_star = (a + b) / 2
                A_star = mp_R_inv_plus_beta(k_star, alpha_mp, m, sites, betas_mp)
                det_res = abs(mp.det(A_star))
                assert det_res < mp.mpf("1e-40"), f"Root residual too large: {det_res}"
                # Check simplicity: at least one (K-1)x(K-1) principal cofactor nonzero (actually tridiagonal off-diag != 0 implies nullity <= 1)
                roots.append((j, k_star, det_res))

    assert len(roots) == n_minus, f"Root count {len(roots)} != n_minus {n_minus}"
    return c_m, n_minus, roots


def verify_k2_parity_swap():
    print("\n=== 3. K=2 PARITY-SWAPPING & BOUNDARY CHECKS ===")
    for (alpha_val, d, m, beta_val, expected_n) in [
        ("4.0", 2, 1, "-5.1", 1),
        ("4.0", 2, 1, "-5.2", 2),
        ("4.0", 1, 1, "-11.0", 2),
        ("4.0", 3, 1, "-4.0", 2),
        ("4.0", 2, 2, "-15.0", 2),
    ]:
        alpha_mp = mp.mpf(alpha_val)
        beta_mp = mp.mpf(beta_val)
        sites = [0, d]
        c_m, n_minus, roots = find_all_gap_roots(alpha_mp, m, sites, [beta_mp, beta_mp])
        assert n_minus == expected_n
        parities = []
        for j, k_star, _ in roots:
            A_star = mp_R_inv_plus_beta(k_star, alpha_mp, m, sites, [beta_mp, beta_mp])
            # Nullvector (v_0, v_d) in conjugated coords: v_d / v_0 = -A[0,0]/A[0,1]
            v_ratio = -A_star[0, 0] / A_star[0, 1]
            u_ratio = ((-1) ** (m * d)) * v_ratio
            phys_par = 1 if u_ratio > 0 else -1
            expected_par = ((-1) ** (m * d)) if j == 0 else -((-1) ** (m * d))
            assert abs(u_ratio - expected_par) < mp.mpf("1e-35"), f"Parity mismatch: {u_ratio} vs {expected_par}"
            parities.append(phys_par)
        print(
            f"  alpha={alpha_val}, d={d}, m={m}, md%2={(m*d)%2}, beta={beta_val}: "
            f"c_m={mp.nstr(c_m, 10)}, n_-={n_minus}, phys_parities={parities}"
        )

    # Exact K=2 boundary check: beta = -2*c_m/d gives exactly 1 open-gap state (second sits at k_high)
    alpha_mp = mp.mpf("4.0")
    k_high = mp_k_high(alpha_mp, 1)
    c1 = k_high**2 / alpha_mp + alpha_mp / 4
    d = 2
    beta_edge = -2 * c1 / d
    # Check eigenvalues of M_1 at beta_edge: lambda_1 = beta_edge < 0, lambda_2 = 0
    # Check at k = k_high - 1e-12: neg_inertia is 1 (not 2!)
    A_edge = mp_R_inv_plus_beta(k_high - mp.mpf("1e-12"), alpha_mp, 1, [0, 2], [beta_edge, beta_edge])
    n_edge = mp_sturm_neg_inertia(A_edge)
    assert n_edge == 1, f"Boundary beta=-2c_1/d gave {n_edge} != 1"
    print(f"  K=2 near-threshold check alpha=4, d=2, m=1, beta=-2*c_1/d={mp.nstr(beta_edge, 12)}: open-gap modes at k_high - 1e-12 = {n_edge}")

    # Strong-barrier width (t_1 >= pi/2) and consecutive gap-edge spacing (> pi/2) assertions
    for a_lbl, a_sb in [("3*pi", 3 * mp.pi), ("10.0", mp.mpf("10.0"))]:
        kh1 = mp_k_high(a_sb, 1)
        kh2 = mp_k_high(a_sb, 2)
        t1 = kh1 - mp.pi
        spacing = kh2 - kh1
        assert t1 >= mp.pi / 2 - mp.mpf("1e-45"), f"Width check failed for alpha={a_lbl}: t1={t1}"
        assert spacing > mp.pi / 2, f"Spacing check failed for alpha={a_lbl}: spacing={spacing}"
        print(
            f"  Strong-barrier width & spacing alpha={a_lbl}: "
            f"t_1={mp.nstr(t1, 13)}, k_high^(2)-k_high^(1)={mp.nstr(spacing, 13)} (> pi/2)"
        )


def main():
    sympy_identities()
    print("\n=== 2. 50-DIGIT MPMATH ROOT COUNTING VS NEGATIVE INERTIA ===")
    test_cases = [
        ("post_astra_k2_1", "4.0", 1, [0, 2], ["-5.1", "-5.1"], 1),
        ("post_astra_k2_2", "4.0", 1, [0, 2], ["-5.2", "-5.2"], 2),
        ("post_astra_k4_m1", "3.5", 1, [0, 1, 4, 6], ["-3.0", "2.0", "-4.5", "-1.0"], 2),
        ("post_astra_k4_m2", "3.5", 2, [0, 1, 4, 6], ["-3.0", "2.0", "-4.5", "-1.0"], 1),
        ("post_astra_k5_m1", "2.0", 1, [0, 2, 5, 9, 10], ["-1.5", "-10.0", "5.0", "-8.0", "1.0"], 2),
        ("post_astra_k5_m3", "2.0", 3, [0, 2, 5, 9, 10], ["-1.5", "-10.0", "5.0", "-8.0", "1.0"], 1),
        ("zero_sum_dipole_m1", "4.0", 1, [0, 1], ["-0.5", "0.5"], 1),
        ("zero_sum_dipole_m4", "4.0", 4, [0, 1], ["-0.5", "0.5"], 1),
        ("zero_sum_quad_m1", "3.0", 1, [0, 2, 5, 6], ["2.0", "-3.0", "4.0", "-3.0"], 1),
        ("zero_sum_quad_m3", "3.0", 3, [0, 2, 5, 6], ["2.0", "-3.0", "4.0", "-3.0"], 1),
        ("pos_sum_escape_m1", "2.0", 1, [0, 1, 3], ["-10.0", "11.0", "1.0"], 1),
        ("pos_sum_escape_m3", "2.0", 3, [0, 1, 3], ["-10.0", "11.0", "1.0"], 1),
        ("pos_sum_escape_m4", "2.0", 4, [0, 1, 3], ["-10.0", "11.0", "1.0"], 0),
        ("strong_3pi_m1", str(3 * mp.pi), 1, [0, 1], ["-3.0", "-3.0"], 1),
        ("strong_10_m1", "10.0", 1, [0, 1], ["-10.5", "-10.5"], 2),
    ]
    for label, a_s, m, sites, b_ss, exp_n in test_cases:
        c_m, n_minus, roots = find_all_gap_roots(mp.mpf(a_s), m, sites, [mp.mpf(b) for b in b_ss])
        assert n_minus == exp_n, f"{label}: got {n_minus}, expected {exp_n}"
        root_str = ", ".join(mp.nstr(r[1], 10) for r in roots)
        print(f"  {label:20s}: alpha={a_s}, m={m}, c_m={mp.nstr(c_m, 10)}, n_-={n_minus}, roots=[{root_str}]")

    verify_k2_parity_swap()
    print("\nALL PYTHON CHECKS PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
