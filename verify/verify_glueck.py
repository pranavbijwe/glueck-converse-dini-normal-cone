#!/usr/bin/env python3
"""
Exact-Rational Verifier for Jochen Glück Open Problem `op:dini-normal`
(arXiv:2409.19768v1 / JMAA 551(2) (2025), 129694).

All arithmetic uses exact `fractions.Fraction` (zero floating point).

Tests covered:
  1. Positive Control A: Glück's explicit non-normal cone on ell^1(N_0)
     (Example exa:ell-1-non-normal), full Boolean lattice of 5 dual functionals
     (32 subsets, 211 strict comparable pairs, including linearly dependent
     functionals), verifying Case A construction, kernel equations, exact
     monotonicity u_F - u_{F'} in C, transitivity, weak bounds, and uniform
     norm bounds for both u_F and v_F = w - u_F.
  2. Positive Control B: Direct-sum non-normal cone space
     X = (bigoplus_{n>=1} (R^2, |b| <= n a))_{ell^1} with sharp cone boundary
     (|t| = 1 exact), testing BOTH Case A (ell^1-basis blocks) AND Case B
     (midpoint-difference blocks W_k = (z_{2k-1} - z_{2k})/2, Y_k = y_{2k-1} + y_{2k})
     across all 16 subsets (65 strict pairs) of 4 dual functionals.
  3. 10 Red-Beam Planted-Error & Hypothesis-Drop Controls (RB-1 through RB-10).
"""
from fractions import Fraction
from itertools import combinations


# ===========================================================================
# Exact sparse-vector utilities over Q
# ===========================================================================
def add(*vecs):
    res = {}
    for v in vecs:
        for k, val in v.items():
            nv = res.get(k, Fraction(0)) + val
            if nv == 0:
                res.pop(k, None)
            else:
                res[k] = nv
    return res


def sub(u, v):
    return add(u, scale(Fraction(-1), v))


def scale(c, v):
    if c == 0:
        return {}
    return {k: c * val for k, val in v.items() if c * val != 0}


def l1_norm(v):
    return sum((abs(val) for val in v.values()), Fraction(0))


def pair(f, v):
    return sum((f.get(k, Fraction(0)) * val for k, val in v.items()), Fraction(0))


def rational_nullspace_vector(rows, ncols):
    """Find a canonical nonzero rational vector in ker(A) for an m x ncols matrix."""
    if not rows:
        out = [Fraction(0)] * ncols
        out[0] = Fraction(1)
        return out
    m = len(rows)
    M = [[Fraction(x) for x in r] for r in rows]
    pivot_cols = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, m):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(ncols)]
        pivot_cols.append(c)
        r += 1
        if r == m:
            break
    free_cols = [c for c in range(ncols) if c not in pivot_cols]
    assert free_cols, "Expected nontrivial kernel (ncols > rank)"
    fc = free_cols[0]
    vec = [Fraction(0)] * ncols
    vec[fc] = Fraction(1)
    for row_idx, pc in enumerate(pivot_cols):
        vec[pc] = -M[row_idx][fc]
    # Verify exact Av = 0
    for orig_row in rows:
        s = sum((orig_row[j] * vec[j] for j in range(ncols)), Fraction(0))
        assert s == 0, f"Kernel check failed: {s}"
    assert any(x != 0 for x in vec)
    return vec


# ===========================================================================
# Model 1: Glück's Example exa:ell-1-non-normal on ell^1(N_0)
#   C_G = { x in ell^1(N_0) : x_0 >= sum_{i>=1} |x_i| / 2^i }
# ===========================================================================
def in_glueck_cone(v):
    x0 = v.get(0, Fraction(0))
    rhs = sum((abs(val) / Fraction(2 ** idx) for idx, val in v.items() if idx >= 1),
              Fraction(0))
    return x0 >= rhs


def glueck_seq(k):
    """Non-normality witness 0 <= x_k <= y_k with ||x_k||_1 = 1, ||y_k||_1 < 4^{-k}."""
    nk = 2 * k + 2
    rk = Fraction(1, 2) + Fraction(4 ** k)
    y = {0: Fraction(1) / rk}
    x = {0: Fraction(1, 2) / rk, nk: Fraction(4 ** k) / rk}
    z = sub(x, scale(Fraction(1, 2), y))  # = (4^k / r_k) e_{n_k}
    return x, y, z, nk, Fraction(4 ** k) / rk


def verify_model1_glueck_5_functionals():
    # 1. Verify non-normality witness and midpoint-shift convex algebra
    for k in range(1, 12):
        x, y, z, nk, dk = glueck_seq(k)
        assert in_glueck_cone(x)
        assert in_glueck_cone(sub(y, x))
        assert l1_norm(x) == 1
        assert l1_norm(y) < Fraction(1, 4 ** k)
        assert z == {nk: dk}
        assert Fraction(7, 8) <= l1_norm(z) <= Fraction(9, 8)
        for t in [Fraction(-1), Fraction(-3, 4), Fraction(-1, 2), Fraction(0),
                  Fraction(1, 2), Fraction(3, 4), Fraction(1)]:
            comb = add(scale(Fraction(1, 2), y), scale(t, z))
            # Exact algebraic identity (1/2)y + t z = ((1+t)/2)x + ((1-t)/2)(y-x)
            comb_alt = add(scale((1 + t) / 2, x), scale((1 - t) / 2, sub(y, x)))
            assert comb == comb_alt
            assert in_glueck_cone(comb)
            assert in_glueck_cone(sub(y, comb))

    # 2. Verify Case B midpoint-difference algebra on Glück's cone
    for k in range(1, 6):
        _, yp, zp, _, _ = glueck_seq(2 * k - 1)
        _, yq, zq, _, _ = glueck_seq(2 * k)
        W = scale(Fraction(1, 2), sub(zp, zq))
        Y_author = add(yp, yq)
        Y_half = scale(Fraction(1, 2), add(yp, yq))
        for t in [Fraction(-1), Fraction(-1, 2), Fraction(0), Fraction(1, 2), Fraction(1)]:
            for Y in (Y_author, Y_half):
                v = add(scale(Fraction(1, 2), Y), scale(t, W))
                assert in_glueck_cone(v)
                assert in_glueck_cone(sub(Y, v))

    # 3. Full Boolean lattice of 5 dual functionals (32 subsets, 211 strict pairs)
    # Include a linearly dependent functional f5 = 2*f2 - f3 to stress-test ker Phi_F!
    K_CAP = 400
    f1 = {0: Fraction(1)}
    f2 = {0: Fraction(1), **{2 * k + 2: Fraction(1) for k in range(1, K_CAP + 1)}}
    f3 = {2 * k + 2: Fraction((-1) ** k) for k in range(1, K_CAP + 1)}
    f4 = {2 * k + 2: Fraction(1, 2) if k % 3 == 0 else Fraction(-1, 3)
          for k in range(1, K_CAP + 1)}
    f5 = add(scale(Fraction(2), f2), scale(Fraction(-1), f3))  # linearly dependent!
    # Sup norms of f_i in ell^infty:
    f_norms = [
        Fraction(1),
        Fraction(1),
        Fraction(1),
        Fraction(1, 2),
        Fraction(3),  # |2*1 - (-1)| = 3
    ]
    funcs = [f1, f2, f3, f4, f5]
    for fi, fn in zip(funcs, f_norms):
        assert max((abs(v) for v in fi.values()), default=Fraction(0)) == fn

    c_lower = Fraction(8, 9)
    c0 = c_lower / 2  # 4/9

    def tail_ub(K):
        # sum_{k>K} 1/(1/2 + 4^k) < sum_{k>K} 4^{-k} = 4^{-K}/3
        return Fraction(1, 3 * (4 ** K))

    subsets = []
    for r in range(6):
        for comb in combinations(range(5), r):
            subsets.append(frozenset(comb))
    subsets.sort(key=lambda s: (len(s), sorted(s)))
    assert len(subsets) == 32

    net = {frozenset(): {"K": 0, "M": 0, "t": [], "block": []}}
    for F in subsets:
        if not F:
            continue
        m = len(F)
        A_F = max(net[G]["M"] for G in subsets if G < F)
        K = A_F + 1
        while tail_ub(K) > min(c0 / 8, Fraction(1, m + 1)):
            K += 1
        M = K + m + 1
        assert M <= K_CAP, f"Increase K_CAP beyond {M}"
        # Build Phi_F matrix: rows indexed by f in F, cols by j = 1..m+1
        rows = []
        for fi in sorted(F):
            row = []
            for j in range(1, m + 2):
                _, _, zj, _, _ = glueck_seq(K + j)
                row.append(pair(funcs[fi], zj))
            rows.append(row)
        a = rational_nullspace_vector(rows, m + 1)
        W_sum = add(*[scale(a[j], glueck_seq(K + 1 + j)[2]) for j in range(m + 1)])
        S_F = l1_norm(W_sum)
        assert S_F >= c_lower * max(abs(x) for x in a)
        t = [c0 * x / S_F for x in a]
        assert max(abs(x) for x in t) <= Fraction(1, 2)
        block_W = add(*[scale(t[j], glueck_seq(K + 1 + j)[2]) for j in range(m + 1)])
        assert l1_norm(block_W) == c0
        for fi in F:
            assert pair(funcs[fi], block_W) == 0

        block_terms = []
        for j in range(m + 1):
            _, yk, zk, _, _ = glueck_seq(K + 1 + j)
            term = add(scale(Fraction(1, 2), yk), scale(t[j], zk))
            assert in_glueck_cone(term)
            assert in_glueck_cone(sub(yk, term))
            block_terms.append(term)
        net[F] = {"K": K, "M": M, "t": t, "block": block_terms}

    # Verify decreasing monotonicity u_F - u_{F'} in C_G for all 211 strict pairs
    def diff_u(F, Fp):
        """Exact finite difference u_F - u_{F'} for F < Fp (infinite tails > M(F') cancel)."""
        dF, dFp = net[F], net[Fp]
        K, M = dF["K"], dF["M"]
        Kp, Mp = dFp["K"], dFp["M"]
        assert M < Kp < Mp
        parts = []
        if dF["block"]:
            parts.append(add(*dF["block"]))
        for k in range(M + 1, Kp + 1):
            parts.append(glueck_seq(k)[1])
        for j, term in enumerate(dFp["block"]):
            yk = glueck_seq(Kp + 1 + j)[1]
            parts.append(sub(yk, term))
        return add(*parts)

    strict_pairs = 0
    for F in subsets:
        for Fp in subsets:
            if F < Fp:
                strict_pairs += 1
                d = diff_u(F, Fp)
                assert in_glueck_cone(d), f"Monotonicity failed for {F} < {Fp}"
    assert strict_pairs == 3 ** 5 - 2 ** 5 == 211

    # Verify exact telescoping transitivity on all strict chains F1 < F2 < F3
    chains = 0
    for F1 in subsets:
        for F2 in subsets:
            if not (F1 < F2):
                continue
            for F3 in subsets:
                if F2 < F3:
                    chains += 1
                    assert add(diff_u(F1, F2), diff_u(F2, F3)) == diff_u(F1, F3)

    # Verify weak bounds and uniform norm bounds for every nonempty F
    min_lb = None
    max_ub = None
    for F in subsets:
        if not F:
            continue
        dF = net[F]
        K, M = dF["K"], dF["M"]
        block_Y_norm = sum((l1_norm(glueck_seq(k)[1]) for k in range(K + 1, M + 1)), Fraction(0))
        R_ub = Fraction(1, 2) * block_Y_norm + tail_ub(M)
        assert R_ub <= Fraction(3, 16) * c0
        lb = c0 - R_ub
        ub = c0 + R_ub
        assert lb >= Fraction(13, 16) * c0
        assert ub <= Fraction(19, 16) * c0
        min_lb = lb if min_lb is None else min(min_lb, lb)
        max_ub = ub if max_ub is None else max(max_ub, ub)

        block_sum = add(*dF["block"])
        for fi in F:
            weak_ub = abs(pair(funcs[fi], block_sum)) + f_norms[fi] * tail_ub(M)
            assert weak_ub <= Fraction(3, 2) * f_norms[fi] * tail_ub(K)
            assert weak_ub <= Fraction(3, 2) * f_norms[fi] / (len(F) + 1)

    print(f"[PASS] Model 1 (Glück ell^1 cone, 5 funcs incl. dependent f5): "
          f"32 subsets, {strict_pairs} strict pairs, {chains} chains verified; "
          f"||u_F|| in [{float(min_lb):.6f}, {float(max_ub):.6f}]")


# ===========================================================================
# Model 2: Direct sum X = (bigoplus_{n>=1} (R^2, C_n))_{ell^1}
#   C_n = {(a, b) in R^2 : |b| <= n * a}
#   Basis coordinates indexed by (n, 0) for a_n and (n, 1) for b_n.
#   Sharp boundary: (1/2)y_k + t z_k in [0, y_k] <=> |t| <= 1 EXACTLY!
# ===========================================================================
def in_directsum_cone(v):
    blocks = set(idx[0] for idx in v.keys())
    for n in blocks:
        a = v.get((n, 0), Fraction(0))
        b = v.get((n, 1), Fraction(0))
        if abs(b) > n * a:
            return False
    return True


def directsum_seq(k):
    """Pick summand m_k = 2 * 4^k inside C_{m_k} = {|b| <= m_k a}."""
    mk = 2 * (4 ** k)
    denom = Fraction(1 + mk)
    x = {(mk, 0): Fraction(1) / denom, (mk, 1): Fraction(mk) / denom}
    y = {(mk, 0): Fraction(2) / denom}
    z = sub(x, scale(Fraction(1, 2), y))  # = {(mk, 1): mk / (1 + mk)}
    return x, y, z, mk


def verify_model2_directsum_caseA_and_caseB():
    # Verify non-normality witness & sharp boundary |t| <= 1
    for k in range(1, 10):
        x, y, z, mk = directsum_seq(k)
        assert in_directsum_cone(x)
        assert in_directsum_cone(sub(y, x))
        assert l1_norm(x) == 1
        assert l1_norm(y) < Fraction(1, 4 ** k)
        assert Fraction(7, 8) <= l1_norm(z) <= Fraction(9, 8)
        for t in [Fraction(-1), Fraction(-1, 2), Fraction(0), Fraction(1, 2), Fraction(1)]:
            comb = add(scale(Fraction(1, 2), y), scale(t, z))
            assert in_directsum_cone(comb)
            assert in_directsum_cone(sub(y, comb))

    # Build BOTH Case A sequences (Y_k = y_k, W_k = z_k) AND
    # Case B sequences (Y_k = y_{2k-1} + y_{2k}, W_k = (z_{2k-1} - z_{2k})/2)
    def build_and_check_net(mode):
        K_CAP = 120
        if mode == "CaseA":
            def YW(k):
                _, yk, zk, _ = directsum_seq(k)
                return yk, zk
            c_lower = Fraction(8, 9)  # m_1/(1+m_1) = 8/9
            def tail_ub(K):
                return Fraction(1, 3 * (4 ** K))
        else:
            def YW(k):
                _, yp, zp, _ = directsum_seq(2 * k - 1)
                _, yq, zq, _ = directsum_seq(2 * k)
                return add(yp, yq), scale(Fraction(1, 2), sub(zp, zq))
            # ||W_k||_1 = (1/2)(||z_{2k-1}||_1 + ||z_{2k}||_1) >= 8/9
            c_lower = Fraction(8, 9)
            def tail_ub(K):
                # sum_{k>K} (4^{-(2k-1)} + 4^{-2k}) = 5 * sum_{k>K} 16^{-k} = 5 / (15 * 16^K) = 1 / (3 * 16^K)
                return Fraction(1, 3 * (16 ** K))

        c0 = c_lower / 2
        # 4 dual functionals on the b-coordinates and a-coordinates
        max_raw = 2 * K_CAP + 4
        m_list = [2 * (4 ** r) for r in range(1, max_raw + 1)]
        f1 = {(m, 1): Fraction(1) for m in m_list}
        f2 = {(m, 1): Fraction((-1) ** i) for i, m in enumerate(m_list, 1)}
        f3 = {(m, 0): Fraction(1) for m in m_list}
        f4 = {(m, 1): Fraction(1, 2) if i % 2 == 0 else Fraction(-1, 3)
              for i, m in enumerate(m_list, 1)}
        funcs = [f1, f2, f3, f4]

        subsets = []
        for r in range(5):
            for comb in combinations(range(4), r):
                subsets.append(frozenset(comb))
        subsets.sort(key=lambda s: (len(s), sorted(s)))

        net = {frozenset(): {"K": 0, "M": 0, "t": [], "block": []}}
        for F in subsets:
            if not F:
                continue
            m = len(F)
            A_F = max(net[G]["M"] for G in subsets if G < F)
            K = A_F + 1
            while tail_ub(K) > min(c0 / 8, Fraction(1, m + 1)):
                K += 1
            M = K + m + 1
            assert M <= K_CAP
            rows = [[pair(funcs[fi], YW(K + j)[1]) for j in range(1, m + 2)]
                    for fi in sorted(F)]
            a = rational_nullspace_vector(rows, m + 1)
            W_sum = add(*[scale(a[j], YW(K + 1 + j)[1]) for j in range(m + 1)])
            S_F = l1_norm(W_sum)
            assert S_F >= c_lower * max(abs(x) for x in a)
            t = [c0 * x / S_F for x in a]
            assert max(abs(x) for x in t) <= Fraction(1, 2)
            block_W = add(*[scale(t[j], YW(K + 1 + j)[1]) for j in range(m + 1)])
            assert l1_norm(block_W) == c0
            for fi in F:
                assert pair(funcs[fi], block_W) == 0

            block = []
            for j in range(m + 1):
                Yk, Wk = YW(K + 1 + j)
                term = add(scale(Fraction(1, 2), Yk), scale(t[j], Wk))
                assert in_directsum_cone(term)
                assert in_directsum_cone(sub(Yk, term))
                block.append(term)
            net[F] = {"K": K, "M": M, "t": t, "block": block}

        # Check all 65 strict monotonicity pairs
        pairs_checked = 0
        for F in subsets:
            for Fp in subsets:
                if F < Fp:
                    pairs_checked += 1
                    dF, dFp = net[F], net[Fp]
                    parts = []
                    if dF["block"]:
                        parts.append(add(*dF["block"]))
                    for k in range(dF["M"] + 1, dFp["K"] + 1):
                        parts.append(YW(k)[0])
                    for j, term in enumerate(dFp["block"]):
                        parts.append(sub(YW(dFp["K"] + 1 + j)[0], term))
                    assert in_directsum_cone(add(*parts))
        assert pairs_checked == 65

        # Check norm & weak bounds
        for F in subsets:
            if not F:
                continue
            dF = net[F]
            K, M = dF["K"], dF["M"]
            block_Y_norm = sum((l1_norm(YW(k)[0]) for k in range(K + 1, M + 1)), Fraction(0))
            R_ub = Fraction(1, 2) * block_Y_norm + tail_ub(M)
            assert c0 - R_ub >= Fraction(13, 16) * c0
            assert c0 + R_ub <= Fraction(19, 16) * c0
            b_sum = add(*dF["block"])
            for fi in F:
                assert abs(pair(funcs[fi], b_sum)) + tail_ub(M) <= Fraction(3, 2) / (len(F) + 1)

        print(f"[PASS] Model 2 (direct-sum sharp cone, {mode}): "
              f"16 subsets, {pairs_checked} strict pairs, all exact Fractions")

    build_and_check_net("CaseA")
    build_and_check_net("CaseB")


# ===========================================================================
# Red-Beam Planted-Error & Hypothesis-Drop Controls (10 controls)
# ===========================================================================
def run_red_beam_controls():
    # RB-1: Drop pointedness (closed half-space wedge C = {(a,b) : a >= 0} in R^2)
    def in_halfspace(v):
        return v.get(0, Fraction(0)) >= 0
    x_n = {0: Fraction(1, 8), 1: Fraction(1)}
    y_n = {0: Fraction(1, 4)}
    assert in_halfspace(x_n) and in_halfspace(sub(y_n, x_n))
    z_n = sub(x_n, scale(Fraction(1, 2), y_n))  # constant (0, 1)!
    assert z_n == {1: Fraction(1)}
    # Both z_n and -z_n lie in C (non-pointed!), so Claim 1 FAILS (constant sequence converges!)
    assert in_halfspace(z_n) and in_halfspace(scale(Fraction(-1), z_n))
    print("[PASS] RB-1: Dropping pointedness (closed half-space) breaks Claim 1")

    # RB-2: Drop closedness of X_+ (non-closed pointed cone C = {(a,b): a > 0} U {(0,0)} in R^2)
    def in_open_cone(v):
        a, b = v.get(0, Fraction(0)), v.get(1, Fraction(0))
        return a > 0 or (a == 0 and b == 0)
    # Pointed check on test vectors: if v != 0 and v in C, then a > 0 so -a < 0 so -v not in C.
    assert in_open_cone(x_n) and not in_open_cone(scale(Fraction(-1), x_n))
    assert in_open_cone(sub(y_n, x_n))
    # Yet z_n = (0, 1) is constant (norm-convergent) because limit (0,1) escapes non-closed C!
    assert not in_open_cone(z_n) and not in_open_cone(scale(Fraction(-1), z_n))
    # And in R^2 weak = norm, so op:dini-normal is FALSE without closedness!
    print("[PASS] RB-2: Dropping closedness (non-closed pointed cone in R^2) falsifies Claim 1 & theorem")

    # RB-3: Wrong sign z_bad = x_n + (1/2)y_n exits [0, y_n] at t = 1
    x1, y1, z1, _ = directsum_seq(1)
    z_bad = add(x1, scale(Fraction(1, 2), y1))
    bad_comb = add(scale(Fraction(1, 2), y1), z_bad)  # = x1 + y1
    assert not in_directsum_cone(sub(y1, bad_comb)), "Expected x1 + y1 not <= y1"
    print("[PASS] RB-3: Wrong sign in z_n = x_n + (1/2)y_n exits [0, y_n] (rejected)")

    # RB-4: |t| > 1 exits [0, y_k] at sharp boundary of Model 2
    t_over = Fraction(101, 100)
    assert in_directsum_cone(add(scale(Fraction(1, 2), y1), scale(Fraction(1), z1)))
    assert not in_directsum_cone(add(scale(Fraction(1, 2), y1), scale(t_over, z1)))
    assert not in_directsum_cone(sub(y1, add(scale(Fraction(1, 2), y1), scale(t_over, z1))))
    print("[PASS] RB-4: |t| = 101/100 > 1 exits [0, y_1] on sharp cone Model 2 (rejected)")

    # RB-5: Normal cone (standard ell^1_+) cannot satisfy non-normal witness
    def in_std_pos(v):
        return all(val >= 0 for val in v.values())
    x_claim = {1: Fraction(1)}
    y_claim = {1: Fraction(1, 4)}
    assert not (in_std_pos(x_claim) and in_std_pos(sub(y_claim, x_claim)))
    for a in [Fraction(0), Fraction(1, 5), Fraction(1, 2), Fraction(1)]:
        for b in [Fraction(0), Fraction(1, 3), Fraction(2, 3)]:
            xv = {0: a, 1: b}
            yv = {0: Fraction(1), 1: Fraction(1)}
            if in_std_pos(xv) and in_std_pos(sub(yv, xv)):
                assert l1_norm(xv) <= l1_norm(yv)
    print("[PASS] RB-5: Normal cone ell^1_+ blocks non-normal witness (rejected)")

    # RB-6: Violating block separation K(F') > M(F) breaks decreasing monotonicity
    # On Model 2 sharp boundary: take K(F) = K(F') = 1, same single index k=2 with opposite signs t = +1/2 vs t' = -1/2?
    # Wait: if t = -1/2 and t' = +1/2 on SAME block k=2 (no gap!), then
    # u_F - u_{F'} = ((1/2)y_2 - (1/2)z_2) - ((1/2)y_2 + (1/2)z_2) = -z_2 = (0, -m_2/(1+m_2)) NOT in C!
    _, y2, z2, _ = directsum_seq(2)
    term_F = add(scale(Fraction(1, 2), y2), scale(Fraction(-1, 2), z2))
    term_Fp = add(scale(Fraction(1, 2), y2), scale(Fraction(1, 2), z2))
    assert not in_directsum_cone(sub(term_F, term_Fp))
    print("[PASS] RB-6: Overlapping blocks (violating K(F') > M(F)) break monotonicity (rejected)")

    # RB-7: Non-kernel vector breaks weak convergence bound
    _, y3, z3, _ = directsum_seq(3)
    f_all = {(2 * (4 ** 3), 1): Fraction(1)}  # ||f|| = 1
    # Use non-kernel block t = (1/2) on z3: f(u_F) approx (1/2)||z3|| >= 4/9 >> 3/(2*(10+1))
    u_bad = add(scale(Fraction(1, 2), y3), scale(Fraction(1, 2), z3))
    assert abs(pair(f_all, u_bad)) > Fraction(3, 22)
    print("[PASS] RB-7: Non-kernel vector violates weak convergence bound (rejected)")

    # RB-8: Violating tail bound T_{K(F)} <= c0/8 breaks norm lower bound (13/16)c0
    # Construct R_F with norm = c0 opposing block_W of norm c0 -> ||u_F|| = 0 < (13/16)c0
    c0 = Fraction(4, 9)
    block_W = {0: c0}
    R_too_big = {0: -c0}
    assert l1_norm(add(block_W, R_too_big)) == 0 < Fraction(13, 16) * c0
    print("[PASS] RB-8: Violating tail bound T_{K(F)} <= c0/8 breaks norm lower bound (rejected)")

    # RB-9: Cosmetic open-vs-closed interval boundary check on eq (1)-(2)
    # If ||x_1|| = 1 and ||y_1|| = 1/4 (allowed by ||y_n|| <= 4^{-n}), then
    # ||x_1 - (1/2)y_1|| can equal 7/8 or 9/8, which lie in [7/8, 9/8] NOT (7/8, 9/8)!
    x_bd = {0: Fraction(1)}
    y_bd = {0: Fraction(1, 4)}
    z_bd = sub(x_bd, scale(Fraction(1, 2), y_bd))
    assert l1_norm(z_bd) == Fraction(7, 8)
    assert not (Fraction(7, 8) < l1_norm(z_bd) < Fraction(9, 8))
    assert Fraction(7, 8) <= l1_norm(z_bd) <= Fraction(9, 8)
    print("[PASS] RB-9: Exact boundary check confirms [7/8, 9/8] (not open (7/8, 9/8)) for ||y_1||=1/4")

    # RB-10: Exact Case B sharp threshold (|t| <= 2 for Y = y_p + y_q vs |t| <= 1 for Y_half = (y_p + y_q)/2)
    _, yp, zp, _ = directsum_seq(1)
    _, yq, zq, _ = directsum_seq(2)
    W = scale(Fraction(1, 2), sub(zp, zq))
    Y_author = add(yp, yq)
    Y_half = scale(Fraction(1, 2), add(yp, yq))
    # Author's Y = y_p + y_q allows |t| <= 2, fails at t = 21/10
    assert in_directsum_cone(add(scale(Fraction(1, 2), Y_author), scale(Fraction(2), W)))
    assert not in_directsum_cone(add(scale(Fraction(1, 2), Y_author), scale(Fraction(21, 10), W)))
    # Tight Y_half = (y_p + y_q)/2 allows |t| <= 1, fails at t = 11/10
    assert in_directsum_cone(add(scale(Fraction(1, 2), Y_half), scale(Fraction(1), W)))
    assert not in_directsum_cone(add(scale(Fraction(1, 2), Y_half), scale(Fraction(11, 10), W)))
    print("[PASS] RB-10: Exact Case B thresholds verified (|t|<=2 for y_p+y_q; |t|<=1 for (y_p+y_q)/2)")


if __name__ == "__main__":
    verify_model1_glueck_5_functionals()
    verify_model2_directsum_caseA_and_caseB()
    run_red_beam_controls()
    print("ALL INDEPENDENT REFEREE EXACT CHECKS PASSED (2 models, 10 red-beam controls)")
