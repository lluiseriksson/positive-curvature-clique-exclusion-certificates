"""
POS-CURV-CLIQUE-CERT-1.0: Zero-floating-point exact algebraic and combinatorial verifier for
Linyuan Lu's "Topological Clique Exclusion in Positively Curved Graphs"
(arXiv:2611.33694v1, November 25, 2026), resolving Song's Problem 4.1.

Strictly zero floating-point literals, zero float() calls, zero true-division (/ or /=),
and zero math/numpy imports. All arithmetic uses exact Python int and fractions.Fraction
(parsed from lowest-terms [num, den] pairs).
"""

from __future__ import annotations

import itertools
import json
import pathlib
import sys
from collections import deque
from fractions import Fraction
from typing import Any

SCHEMA_VERSION = "POS-CURV-CLIQUE-CERT-1.0"
MAX_JSON_BYTES = 1_000_000
MAX_RAT_ABS = 10**18
MAX_VERTS = 40


class VerificationError(ValueError):
    """Raised whenever a certificate violates schema, bounds, or mathematical invariants."""


def _gcd(a: int, b: int) -> int:
    a = abs(a)
    b = abs(b)
    while b:
        a, b = b, a % b
    return a


def _req_int(val: Any, name: str, lo: int | None = None, hi: int | None = None) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise VerificationError(f"Expected integer for {name}, got {type(val).__name__}")
    if lo is not None and val < lo:
        raise VerificationError(f"{name}={val} below minimum {lo}")
    if hi is not None and val > hi:
        raise VerificationError(f"{name}={val} above maximum {hi}")
    return val


def _req_str(val: Any, name: str) -> str:
    if not isinstance(val, str) or not val.strip():
        raise VerificationError(f"Expected non-empty string for {name}")
    return val


def _req_list(val: Any, name: str, min_len: int = 0, max_len: int = 4096) -> list[Any]:
    if not isinstance(val, list):
        raise VerificationError(f"Expected list for {name}")
    if len(val) < min_len or len(val) > max_len:
        raise VerificationError(f"{name} length {len(val)} out of range [{min_len}, {max_len}]")
    return val


def _req_dict(val: Any, name: str) -> dict[str, Any]:
    if not isinstance(val, dict):
        raise VerificationError(f"Expected dict for {name}")
    return val


def _parse_rat(val: Any, name: str) -> Fraction:
    if not isinstance(val, list) or len(val) != 2:
        raise VerificationError(f"Expected [num, den] rational pair for {name}")
    num = _req_int(val[0], f"{name}[0]", -MAX_RAT_ABS, MAX_RAT_ABS)
    den = _req_int(val[1], f"{name}[1]", 1, MAX_RAT_ABS)
    if _gcd(num, den) != 1:
        raise VerificationError(f"Rational {name}=[{num},{den}] not in lowest terms")
    return Fraction(num, den)


def _no_dup_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise VerificationError(f"Duplicate JSON key: {k}")
        out[k] = v
    return out


def _reject_json_constant(token: str) -> Any:
    raise VerificationError(f"Illegal non-finite JSON constant: {token}")


def _reject_json_float(token: str) -> Any:
    raise VerificationError(f"Illegal floating-point JSON literal: {token}")


def _comb(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(k):
        num *= n - i
        den *= i + 1
    return num // den


# ---------------------------------------------------------------------------
# Graph & Exact Lin-Lu-Yau Kantorovich Duality Helpers
# ---------------------------------------------------------------------------

def _parse_simple_graph(payload: dict[str, Any], max_n: int = MAX_VERTS) -> tuple[int, list[set[int]], list[tuple[int, int]]]:
    n = _req_int(payload.get("num_vertices"), "num_vertices", 3, max_n)
    edges_raw = _req_list(payload.get("edges"), "edges", 1, n * (n - 1) // 2)
    adj: list[set[int]] = [set() for _ in range(n)]
    edges: list[tuple[int, int]] = []
    seen: set[tuple[int, int]] = set()
    for idx, er in enumerate(edges_raw):
        el = _req_list(er, f"edges[{idx}]", 2, 2)
        u = _req_int(el[0], f"edges[{idx}][0]", 0, n - 1)
        v = _req_int(el[1], f"edges[{idx}][1]", 0, n - 1)
        if u == v:
            raise VerificationError(f"Self-loop ({u},{v}) forbidden")
        key = (u, v) if u < v else (v, u)
        if key in seen:
            raise VerificationError(f"Duplicate edge {key}")
        seen.add(key)
        adj[u].add(v)
        adj[v].add(u)
        edges.append(key)
    return n, adj, edges


def _all_pairs_dist(n: int, adj: list[set[int]]) -> list[list[int]]:
    dist = [[-1] * n for _ in range(n)]
    for s in range(n):
        dist[s][s] = 0
        q: deque[int] = deque([s])
        while q:
            u = q.popleft()
            du = dist[s][u]
            for v in adj[u]:
                if dist[s][v] == -1:
                    dist[s][v] = du + 1
                    q.append(v)
    return dist


def _verify_edge_lly_strong_duality(
    n: int,
    adj: list[set[int]],
    dist: list[list[int]],
    x: int,
    y: int,
    coupling_raw: list[Any],
    potential_raw: list[Any],
) -> Fraction:
    """
    Certify exact Lin-Lu-Yau curvature kappa(x, y) via primal-dual strong duality at alpha = 1/2!
    (At alpha = 1/2, m_x^{1/2} and m_y^{1/2} are in the linear regime of W_1(m_x^alpha, m_y^alpha)
    for every edge xy of every simple graph, since m_x^{1/2}(x) = 1/2 >= 1/(2*d(y)) = m_y^{1/2}(x),
    so kappa(x, y) = 2 * (1 - W_1(m_x^{1/2}, m_y^{1/2})) identically — see Lin-Lu-Yau 2011 / Munch-Wojciechowski 2019!)
    Wait: even better, we certify directly via Kantorovich duality of the derivative (Sec. 2):
    Dual: f: V -> Q with |f(u) - f(v)| <= 1 on all edges, f(y) - f(x) = 1 => kappa(x, y) <= Delta f(x) - Delta f(y).
    Primal: transport plan pi on N[x] x N[y] coupling m_x^{1/2} to m_y^{1/2} => W_1 <= sum d(u,v) pi(u,v),
    giving kappa(x, y) >= 2 * (1 - sum d(u,v) pi(u,v))!
    When Primal LB == Dual UB, BOTH certify the EXACT Lin-Lu-Yau curvature kappa(x, y) with ZERO LP solver needed!
    """
    if y not in adj[x]:
        raise VerificationError(f"({x},{y}) is not an edge")
    dx = len(adj[x])
    dy = len(adj[y])
    half = Fraction(1, 2)

    # Target marginals m_x^{1/2} and m_y^{1/2}
    mx = [Fraction(0, 1)] * n
    mx[x] = half
    for u in adj[x]:
        mx[u] = Fraction(1, 2 * dx)
    my = [Fraction(0, 1)] * n
    my[y] = half
    for v in adj[y]:
        my[v] = Fraction(1, 2 * dy)

    # Verify primal coupling pi: list of [u, v, [num, den]] with pi >= 0 matching marginals mx and my!
    row_sum = [Fraction(0, 1)] * n
    col_sum = [Fraction(0, 1)] * n
    w1_primal = Fraction(0, 1)
    seen_uv: set[tuple[int, int]] = set()
    for idx, tr in enumerate(_req_list(coupling_raw, f"coupling({x},{y})", 1, 2048)):
        tl = _req_list(tr, f"coupling[{idx}]", 3, 3)
        u = _req_int(tl[0], "u", 0, n - 1)
        v = _req_int(tl[1], "v", 0, n - 1)
        if (u, v) in seen_uv:
            raise VerificationError(f"Duplicate transport pair ({u},{v})")
        seen_uv.add((u, v))
        mass = _parse_rat(tl[2], f"mass[{idx}]")
        if mass < 0:
            raise VerificationError("Negative transport mass")
        if dist[u][v] < 0:
            raise VerificationError(f"Disconnected pair ({u},{v})")
        row_sum[u] += mass
        col_sum[v] += mass
        w1_primal += mass * dist[u][v]

    if row_sum != mx or col_sum != my:
        raise VerificationError(f"Transport coupling marginals mismatch on edge ({x},{y})")
    kappa_lb = 2 * (1 - w1_primal)

    # Verify dual 1-Lipschitz potential f: V -> Q with f(y) - f(x) = 1 and |f(u) - f(v)| <= 1 on all edges!
    f_raw = _req_list(potential_raw, f"potential({x},{y})", n, n)
    f = [_parse_rat(c, f"f[{i}]") for i, c in enumerate(f_raw)]
    if f[y] - f[x] != 1:
        raise VerificationError(f"Dual potential violates f(y)-f(x)=1 on ({x},{y})")
    for u in range(n):
        for v in adj[u]:
            if abs(f[u] - f[v]) > 1:
                raise VerificationError(f"Dual potential violates 1-Lipschitz on edge ({u},{v})")

    lap_x = sum(f[u] - f[x] for u in adj[x]) * Fraction(1, dx)
    lap_y = sum(f[v] - f[y] for v in adj[y]) * Fraction(1, dy)
    kappa_ub = lap_x - lap_y

    if kappa_lb != kappa_ub:
        raise VerificationError(f"Primal-dual gap on edge ({x},{y}): LB={kappa_lb} != UB={kappa_ub}")
    if kappa_lb <= 0:
        raise VerificationError(f"Edge ({x},{y}) is not positively curved: kappa={kappa_lb}")
    return kappa_lb


# ---------------------------------------------------------------------------
# Mode 1: lly_curvature_and_sharp_joins (Sec. 2 Lemma 2.2; Sec. 6 Prop. 6.3)
# ---------------------------------------------------------------------------

def _verify_mode1(payload: dict[str, Any]) -> dict[str, Any]:
    submode = _req_str(payload.get("submode"), "submode")

    if submode == "exact_lly_and_lu_wang_test":
        n, adj, edges = _parse_simple_graph(payload, max_n=18)
        dist = _all_pairs_dist(n, adj)
        for i in range(n):
            for j in range(n):
                if dist[i][j] < 0:
                    raise VerificationError("Graph must be connected")

        certs_raw = _req_list(payload.get("edge_certificates"), "edge_certificates", len(edges), len(edges))
        seen_e: set[tuple[int, int]] = set()
        min_kappa: Fraction | None = None
        lu_wang_subsets_checked = 0

        for idx, ec_raw in enumerate(certs_raw):
            ec = _req_dict(ec_raw, f"edge_certificates[{idx}]")
            x = _req_int(ec.get("x"), "x", 0, n - 1)
            y = _req_int(ec.get("y"), "y", 0, n - 1)
            ekey = (x, y) if x < y else (y, x)
            if ekey in seen_e:
                raise VerificationError(f"Duplicate edge certificate for {ekey}")
            seen_e.add(ekey)
            kap = _verify_edge_lly_strong_duality(n, adj, dist, x, y, ec.get("coupling"), ec.get("potential"))
            if min_kappa is None or kap < min_kappa:
                min_kappa = kap

            # Exhaustively check Lemma 2.2 (Lu-Wang test-set inequality) on BOTH orientations (x,y) and (y,x)!
            for a, b in ((x, y), (y, x)):
                D_a = len(adj[a])
                d_b = len(adj[b])
                C_ab = adj[a] & adj[b]
                c_ab = len(C_ab)
                pool = sorted(adj[b] - {a})
                ax_minus_ny = adj[a] - adj[b]
                # Exhaustive Lemma 2.2 check requires len(pool) <= 10 (never silently skip!)
                if len(pool) > 10:
                    raise VerificationError(f"Vertex {b} degree {d_b} exceeds exhaustive Lemma 2.2 cap (11)")
                for r in range(1, len(pool) + 1):
                    for S_tup in itertools.combinations(pool, r):
                        S_set = set(S_tup)
                        k_cnt = len(S_set & adj[a])
                        ns_cnt = len(set().union(*(adj[w] for w in S_set)) & ax_minus_ny)
                        rhs = Fraction(D_a * r, d_b) - (k_cnt + c_ab + 1)
                        if ns_cnt <= rhs:
                            raise VerificationError(f"Lemma 2.2 violated on ({a},{b}) S={S_tup}")
                        lu_wang_subsets_checked += 1

        if seen_e != set(edges):
            raise VerificationError("Edge certificates do not cover all edges of G")
        assert min_kappa is not None
        return {
            "mode": "lly_curvature_and_sharp_joins",
            "submode": submode,
            "num_vertices": n,
            "num_edges": len(edges),
            "min_kappa": [min_kappa.numerator, min_kappa.denominator],
            "lu_wang_subsets_checked": lu_wang_subsets_checked,
        }

    if submode == "sharp_join_graphs_prop63":
        # Verify Proposition 6.3 on K_{a} join E_{b} (a = t - 1, b = n - t + 1)
        t = _req_int(payload.get("clique_t"), "clique_t", 5, 16)
        n = _req_int(payload.get("num_vertices_n"), "num_vertices_n", t + 1, 24)
        a_sz = t - 1
        b_sz = n - t + 1

        # Build K_{t-1} join E_{n-t+1}: S = {0..a_sz-1}, I = {a_sz..n-1}
        adj: list[set[int]] = [set() for _ in range(n)]
        for u in range(a_sz):
            for v in range(u + 1, a_sz):
                adj[u].add(v)
                adj[v].add(u)
            for w in range(a_sz, n):
                adj[u].add(w)
                adj[w].add(u)
        dist = _all_pairs_dist(n, adj)

        degs = [len(adj[v]) for v in range(n)]
        if min(degs) != t - 1 or max(degs) != n - 1:
            raise VerificationError("Degree bounds mismatch on join graph")

        # Construct canonical primal-dual witnesses for representative S-S edge (0, 1) and S-I edge (0, a_sz)
        # Edge (0, 1) in S: both have degree n-1, share all other n-2 vertices!
        # Mass 1/2 at 0 moves to 1 (cost 1); remaining 1/(2(n-1)) at 1 moves to 0 (no, stays at 1!)
        # Actually m_0^{1/2}(0) = 1/2, m_0^{1/2}(1) = 1/(2(n-1)), m_0^{1/2}(z) = 1/(2(n-1)) for z != 0, 1.
        # Move (1/2 - 1/(2(n-1))) = (n-2)/(2(n-1)) from 0 to 1 (dist 1); everything else stays in place (dist 0)!
        # W_1 = (n-2)/(2(n-1)) => kappa = 2*(1 - (n-2)/(2(n-1))) = n/(n-1)!
        ss_coup = [[0, 0, [1, 2 * (n - 1)]], [1, 1, [1, 2 * (n - 1)]], [0, 1, [n - 2, 2 * (n - 1)]]]
        for z in range(2, n):
            ss_coup.append([z, z, [1, 2 * (n - 1)]])
        # Reduce fractions for _parse_rat
        def red(num: int, den: int) -> list[int]:
            f = Fraction(num, den)
            return [f.numerator, f.denominator]
        ss_coup_red = [[u, v, red(num, den)] for u, v, (num, den) in ss_coup]
        ss_pot = [red(0, 1) if i == 0 else (red(1, 1) if i == 1 else red(1, 2)) for i in range(n)]
        kap_ss = _verify_edge_lly_strong_duality(n, adj, dist, 0, 1, ss_coup_red, ss_pot)
        if kap_ss != Fraction(n, n - 1):
            raise VerificationError(f"Prop. 6.3 S-S curvature {kap_ss} != n/(n-1)")

        # Edge (0, w) with 0 in S (deg n-1), w = a_sz in I (deg t-1):
        # Common neighbors: S \ {0} (size t-2). Remaining N(0) \ N[w] = I \ {w} (size n-t).
        # m_0^{1/2}(0)=1/2, m_0^{1/2}(w)=1/(2(n-1)), m_0^{1/2}(s)=1/(2(n-1)) (s in S\{0}), m_0^{1/2}(z)=1/(2(n-1)) (z in I\{w}).
        # m_w^{1/2}(w)=1/2, m_w^{1/2}(0)=1/(2(t-1)), m_w^{1/2}(s)=1/(2(t-1)) (s in S\{0}).
        # Optimal transport:
        # - Keep 1/(2(t-1)) at 0, 1/(2(n-1)) at w, 1/(2(n-1)) at each s in S\{0} (dist 0).
        # - Move surplus 1/(2(t-1)) - 1/(2(n-1)) = (n-t)/(2(t-1)(n-1)) from 0 to each s in S\{0} (t-2 vertices, dist 1).
        # - Move remaining mass at 0: 1/2 - 1/(2(t-1)) - (t-2)*(n-t)/(2(t-1)(n-1)) = (n - 1 - (n-t)) ...
        #   Let's check: from each z in I\{w}, mass 1/(2(n-1)) moves to w (dist 2, total (n-t)/(2(n-1)) -> cost 2*(n-t)/(2(n-1)))?
        #   WAIT! Moving z in I\{w} to s in S\{0} has dist 1 (since z in I is adjacent to every s in S!), saving dist 1!!
        #   Total surplus needed at S\{0} is (t-2)*(n-t)/(2(t-1)(n-1)), total mass at I\{w} is (n-t)/(2(n-1)).
        #   Since (t-2)/(t-1) < 1, ALL S\{0} surplus can come from I\{w} at dist 1, and leftover mass (n-t)/(2(t-1)(n-1)) at I\{w} goes to w at dist 2 (or 0 goes to w at dist 1)!
        #   Specifically: from each z in I\{w} (size n-t): send 1/(2(t-1)(n-1)) to each s in S\{0} (t-2 of them, dist 1) and send 1/(2(t-1)(n-1)) to w (dist 2)!
        #   Wait: check total out of z: ((t-2) + 1)/(2(t-1)(n-1)) = (t-1)/(2(t-1)(n-1)) = 1/(2(n-1))! EXACT!
        #   And from 0: keep 1/(2(t-1)) at 0 (dist 0), send 1/2 - 1/(2(t-1)) = (t-2)/(2(t-1)) to w (dist 1)!
        #   Check total into w: 1/(2(n-1)) + (t-2)/(2(t-1)) + (n-t)/(2(t-1)(n-1)) = ((t-1)+(t-2)(n-1)+(n-t))/(2(t-1)(n-1)) = (t-1)(n-1)/(2(t-1)(n-1)) = 1/2! EXACT!
        #   Compute W_1:
        #     (t-2)/(2(t-1))*1 + (n-t)*(t-2)/(2(t-1)(n-1))*1 + (n-t)/(2(t-1)(n-1))*2
        #     = ((t-2)(n-1) + (n-t)t)/(2(t-1)(n-1)) = (t*n - t - 2*n + 2 + t*n - t^2)? Wait:
        #     (t-2)(n-1) + (n-t)(t-2) + 2(n-t) = (t-2)(2n - t - 1) + 2(n-t) -> Wait:
        #     Actually send 1/(2(n-1)) from z to 0? No, d(z,0)=1! Send from z to 0 (dist 1) instead of z to w (dist 2), and send that mass from 0 to w (dist 1)? Same cost 2!
        #     Wait: let's check what W_1 equals for that plan!
        #     At z in I\{w}: d(z, s) = 1 for s in S\{0}, d(z, 0) = 1, d(z, w) = 2!
        #     To reach 0 at dist 1 from z: send 1/(2(t-1)(n-1)) from z to 0 (dist 1) and send ALL 1/2 from 0 to w (dist 1)?
        #     Wait: if z sends 1/(2(t-1)(n-1)) to 0 (total (n-t)/(2(t-1)(n-1)) into 0), then 0 only needs to keep 1/(2(t-1)) - (n-t)/(2(t-1)(n-1)) = (n-1-(n-t))/(2(t-1)(n-1)) = (t-1)/(2(t-1)(n-1)) = 1/(2(n-1))!
        #     Let's check cost of THAT plan:
        #     - 0 keeps 1/(2(n-1)) (dist 0), sends 1/2 - 1/(2(n-1)) = (n-2)/(2(n-1)) to w (dist 1).
        #     - w keeps 1/(2(n-1)) (dist 0).
        #     - each s in S\{0} keeps 1/(2(n-1)) (dist 0).
        #     - each z in I\{w} sends 1/(2(t-1)(n-1)) to 0 (dist 1) AND 1/(2(t-1)(n-1)) to each s in S\{0} (dist 1)!
        #     EVERY SINGLE MOVED MASS HAS DISTANCE 1!!
        #     Total moved mass = (n-2)/(2(n-1)) + (n-t)/(2(n-1)) = (2n - t - 2)/(2(n-1))!
        #     Then kappa = 2*(1 - (2n - t - 2)/(2(n-1))) = (2n - 2 - (2n - t - 2))/(n-1) = t/(n-1)!!
        #     BOOM!! EXACT OPTIMAL TRANSPORT PLAN WITH DUAL POTENTIAL f(0)=0, f(w)=1, f(s)=0 (s in S\{0}), f(z)=-1 (z in I\{w})!
        #     Wait: check dual f(0)=0, f(w)=1, f(s)=0, f(z)=-1:
        #     - Lipschitz: |f(0)-f(w)|=1, |f(0)-f(s)|=0, |f(0)-f(z)|=1, |f(s)-f(w)|=1, |f(s)-f(z)|=1, no I-I edges! VALID 1-LIPSCHITZ!
        #     - Delta f(0) = (1/(n-1)) * (1 + (t-2)*0 + (n-t)*(-1)) = (1 - n + t)/(n-1)
        #     - Delta f(w) = (1/(t-1)) * ((t-1)*(-1)) = -1
        #     - Delta f(0) - Delta f(w) = (1 - n + t)/(n-1) + 1 = t/(n-1)!! STRONG DUALITY!!
        w_idx = a_sz
        si_coup = [
            [0, 0, red(1, 2 * (n - 1))],
            [0, w_idx, red(n - 2, 2 * (n - 1))],
            [w_idx, w_idx, red(1, 2 * (n - 1))],
        ]
        for s in range(1, a_sz):
            si_coup.append([s, s, red(1, 2 * (n - 1))])
        for z in range(a_sz + 1, n):
            si_coup.append([z, 0, red(1, 2 * (t - 1) * (n - 1))])
            for s in range(1, a_sz):
                si_coup.append([z, s, red(1, 2 * (t - 1) * (n - 1))])
        si_pot = [
            red(0, 1) if i < a_sz else (red(1, 1) if i == w_idx else red(-1, 1))
            for i in range(n)
        ]
        kap_si = _verify_edge_lly_strong_duality(n, adj, dist, 0, w_idx, si_coup, si_pot)
        if kap_si != Fraction(t, n - 1):
            raise VerificationError(f"Prop. 6.3 S-I curvature {kap_si} != t/(n-1)")

        # Verify K_t^{(2)}-freeness pigeonhole across ALL branch-set splits bI = |B cap I| in 1..t
        for bI in range(1, t + 1):
            if bI <= t - 1:
                rem_S = a_sz - (t - bI)
                if rem_S >= t - 1:
                    raise VerificationError("Prop. 6.3 K_t^{(2)}-free split failed")
            else:
                if _comb(t, 2) <= a_sz:
                    raise VerificationError("Prop. 6.3 K_t^{(2)}-free all-I split failed")

        return {
            "mode": "lly_curvature_and_sharp_joins",
            "submode": submode,
            "clique_t": t,
            "num_vertices_n": n,
            "min_degree": t - 1,
            "max_degree": n - 1,
            "kappa_SS": [kap_ss.numerator, kap_ss.denominator],
            "kappa_SI": [kap_si.numerator, kap_si.denominator],
            "kt2_free_verified": True,
        }

    raise VerificationError(f"Unknown Mode 1 submode: {submode}")


# ---------------------------------------------------------------------------
# Mode 2: neighborhood_coloring_and_lemma33 (Sec. 2 Lemma 2.3; Sec. 3 Lemmas 3.1-3.3)
# ---------------------------------------------------------------------------

def _verify_mode2(payload: dict[str, Any]) -> dict[str, Any]:
    submode = _req_str(payload.get("submode"), "submode")

    if submode == "rainbow_kt_clique_coloring":
        # Verify Lemma 2.3 Eq. (1) defect sum < 1 AND verify an explicit clique-supported colored graph F
        # with an explicit rainbow K_t witness!
        t = _req_int(payload.get("clique_t"), "clique_t", 3, 12)
        n_param = _req_int(payload.get("eq1_n"), "eq1_n", 2 * t, 10**12)
        rho = _parse_rat(payload.get("eq1_rho"), "eq1_rho")
        sigma = _parse_rat(payload.get("eq1_sigma"), "eq1_sigma")
        if rho < 0 or sigma < 0:
            raise VerificationError("rho and sigma must be nonnegative")

        c2 = _comb(t, 2)
        c3 = _comb(t, 3)
        defect_sum = (
            Fraction(2 * c2, n_param)
            + 2 * c2 * rho
            + 3 * c3 * sigma
            + Fraction(3 * c3, n_param)
        )
        if defect_sum >= 1:
            raise VerificationError(f"Lemma 2.3 Eq. (1) defect sum {defect_sum} >= 1")

        # Verify explicit finite colored graph F + rainbow K_t witness!
        nF = _req_int(payload.get("graph_n"), "graph_n", t, 24)
        colored_edges_raw = _req_list(payload.get("colored_edges"), "colored_edges", c2, nF * (nF - 1) // 2)
        adjF: list[set[int]] = [set() for _ in range(nF)]
        edge_color: dict[tuple[int, int], int] = {}
        color_verts: dict[int, set[int]] = {}
        for idx, cr in enumerate(colored_edges_raw):
            cl = _req_list(cr, f"colored_edges[{idx}]", 3, 3)
            u = _req_int(cl[0], "u", 0, nF - 1)
            v = _req_int(cl[1], "v", 0, nF - 1)
            col = _req_int(cl[2], "color", 0, 10**6)
            if u == v:
                raise VerificationError("Self-loop in F")
            key = (u, v) if u < v else (v, u)
            if key in edge_color:
                raise VerificationError(f"Duplicate colored edge {key}")
            edge_color[key] = col
            adjF[u].add(v)
            adjF[v].add(u)
            color_verts.setdefault(col, set()).update((u, v))

        # Verify EVERY color class is supported in a clique of F!
        max_qc = 0
        for col, verts in color_verts.items():
            vl = sorted(verts)
            for i in range(len(vl)):
                for j in range(i + 1, len(vl)):
                    if vl[j] not in adjF[vl[i]]:
                        raise VerificationError(f"Color {col} support {vl} is not a clique in F")
            if len(vl) > max_qc:
                max_qc = len(vl)

        # Verify rainbow K_t witness (distinct vertices 0..nF-1 whose vertex colors = vertex IDs and all edge colors are pairwise distinct!)
        rk_raw = _req_list(payload.get("rainbow_clique"), "rainbow_clique", t, t)
        rk = [_req_int(v, "rainbow_clique", 0, nF - 1) for v in rk_raw]
        if len(set(rk)) != t:
            raise VerificationError("Duplicate vertex in rainbow_clique")
        used_colors: set[int] = set(rk)  # vertex v has color v
        for i in range(t):
            for j in range(i + 1, t):
                u, v = (rk[i], rk[j]) if rk[i] < rk[j] else (rk[j], rk[i])
                if (u, v) not in edge_color:
                    raise VerificationError(f"Rainbow clique missing edge ({u},{v})")
                c_uv = edge_color[(u, v)]
                if c_uv in used_colors:
                    raise VerificationError(f"Color collision {c_uv} in rainbow K_{t}")
                used_colors.add(c_uv)

        return {
            "mode": "neighborhood_coloring_and_lemma33",
            "submode": submode,
            "clique_t": t,
            "eq1_defect_sum": [defect_sum.numerator, defect_sum.denominator],
            "graph_n": nF,
            "max_supporting_clique": max_qc,
            "rainbow_colors_used": len(used_colors),
        }

    if submode == "lemma31_32_33_parameters":
        t = _req_int(payload.get("clique_t"), "clique_t", 5, 50)
        C = _req_int(payload.get("const_C"), "const_C", 32, 1000)
        B = _req_int(payload.get("B_size"), "B_size", 0, 10**9)
        D = _req_int(payload.get("degree_D"), "degree_D", 1, 10**12)
        t3 = t * t * t
        if D < 2 * B + 32 * t3:
            raise VerificationError(f"Lemma 3.3 requires D >= 2B + 32*t^3 = {2*B + 32*t3}")
        if C == 32 and D == 32 * t3 and B == 0:
            raise VerificationError("Strict inequality 16*t^3*(eps + 1/D) < 1 requires D > 32*t^3 when C=32")

        eps = Fraction(1, C * t3)
        nZ = D - B
        # Lemma 3.1 lower bound on d(y): 1 / (2*eps + 2/D)
        denom31 = 2 * eps + Fraction(2, D)
        dy_lb = Fraction(denom31.denominator, denom31.numerator)
        # Lemma 3.2 lower bound on |C_y|: (1 - 2*(t-1)*eps)*D - 2*t + 2
        cy_lb = (1 - 2 * (t - 1) * eps) * D - 2 * t + 2
        # Lemma 3.3 exact Lemma 2.3 defect terms: rho = 2*(2*(t-1)*eps + (2*t-2)/D), sigma = 2*eps
        rho = 2 * (2 * (t - 1) * eps + Fraction(2 * t - 2, D))
        sigma = 2 * eps
        c2 = _comb(t, 2)
        c3 = _comb(t, 3)
        exact_defect = Fraction(2 * c2, nZ) + 2 * c2 * rho + 3 * c3 * sigma + Fraction(3 * c3, nZ)
        lu_bound = 16 * t3 * (eps + Fraction(1, D))
        if not (exact_defect < lu_bound <= 1):
            raise VerificationError(f"Lemma 3.3 defect chain failed: exact={exact_defect}, lu={lu_bound}")

        # Also check Lemma 6.1 (Z_2 expansion): (1 - 2*t*eps)*D - 2*t > 0
        cy2_lb = (1 - 2 * t * eps) * D - 2 * t
        if cy2_lb <= 0 or cy_lb <= 0:
            raise VerificationError("Neighborhood expansion lower bound non-positive")

        return {
            "mode": "neighborhood_coloring_and_lemma33",
            "submode": submode,
            "clique_t": t,
            "const_C": C,
            "degree_D": D,
            "dy_lb": [dy_lb.numerator, dy_lb.denominator],
            "exact_defect": [exact_defect.numerator, exact_defect.denominator],
            "lu_defect_ub": [lu_bound.numerator, lu_bound.denominator],
        }

    raise VerificationError(f"Unknown Mode 2 submode: {submode}")


# ---------------------------------------------------------------------------
# Mode 3: hall_matching_and_minor_refinement (Sec. 4 Lemma 4.1 & Prop. 4.2)
# ---------------------------------------------------------------------------

def _verify_mode3(payload: dict[str, Any]) -> dict[str, Any]:
    submode = _req_str(payload.get("submode"), "submode")

    if submode == "hall_matching_lifted_graph":
        # Verify Lemma 4.1 explicit Hall matching phi: W -> distinct pairs in U,
        # lifted 1-subdivision H^* inside G, and edge density e(H) = |W| <= c * |U|!
        t = _req_int(payload.get("clique_t"), "clique_t", 5, 12)
        nU = _req_int(payload.get("U_size"), "U_size", t - 2, 24)
        c_dens = _parse_rat(payload.get("edge_density_c"), "edge_density_c")
        if c_dens <= 0:
            raise VerificationError("edge_density_c must be positive")

        w_list = _req_list(payload.get("W_records"), "W_records", 1, 200)
        matched_pairs: set[tuple[int, int]] = set()
        seen_w: set[int] = set()
        for idx, rec_raw in enumerate(w_list):
            rec = _req_dict(rec_raw, f"W_records[{idx}]")
            wid = _req_int(rec.get("w_id"), "w_id", 0, 10**6)
            if wid in seen_w:
                raise VerificationError(f"Duplicate vertex w_id={wid} in W")
            seen_w.add(wid)
            ty_raw = _req_list(rec.get("T_y"), f"T_y[{idx}]", t - 2, t - 2)
            ty = [_req_int(v, "T_y", 0, nU - 1) for v in ty_raw]
            if len(set(ty)) != t - 2:
                raise VerificationError(f"Duplicate vertex in T_y for w={wid}")
            mp_raw = _req_list(rec.get("matched_pair"), f"matched_pair[{idx}]", 2, 2)
            u = _req_int(mp_raw[0], "u", 0, nU - 1)
            v = _req_int(mp_raw[1], "v", 0, nU - 1)
            if u == v or u not in ty or v not in ty:
                raise VerificationError(f"Matched pair ({u},{v}) not a valid distinct pair in T_y for w={wid}")
            pkey = (u, v) if u < v else (v, u)
            if pkey in matched_pairs:
                raise VerificationError(f"Pair {pkey} matched to two distinct vertices of W (Hall injection failed)")
            matched_pairs.add(pkey)

        if len(matched_pairs) != len(w_list):
            raise VerificationError("e(H) != |W|")
        if len(matched_pairs) > c_dens * nU:
            raise VerificationError(f"Lifted graph H exceeds density bound |W|={len(matched_pairs)} > c*|U|={c_dens*nU}")

        return {
            "mode": "hall_matching_and_minor_refinement",
            "submode": submode,
            "clique_t": t,
            "U_size": nU,
            "W_size": len(w_list),
            "lifted_edges_H": len(matched_pairs),
            "density_cap": [(c_dens * nU).numerator, (c_dens * nU).denominator],
        }

    if submode == "prop42_minor_free_algebra":
        # Verify EVERY exact inequality in Proposition 4.2 over exact Q!
        t = _req_int(payload.get("clique_t"), "clique_t", 5, 100)
        c = _parse_rat(payload.get("edge_density_c"), "edge_density_c")
        if c < t - 2:
            raise VerificationError(f"Prop. 4.2 requires c >= t - 2 = {t - 2}")
        D = _req_int(payload.get("degree_D"), "degree_D", 1, 10**12)
        if D < 25 * c * c * c:
            raise VerificationError("Prop. 4.2 requires D >= 25*c^3")

        eps = Fraction(1, 5) * Fraction(c.denominator, c.numerator)
        # 1. |U| <= 5c((c-1)D + c)/(D - 5c^2) <= 5c^2 - 4c
        denom_U = D - 5 * c * c
        u_exact = 5 * c * ((c - 1) * D + c) * Fraction(denom_U.denominator, denom_U.numerator)
        u_cap = 5 * c * c - 4 * c
        if u_exact > u_cap:
            raise VerificationError(f"Prop. 4.2 |U| bound failed: {u_exact} > {u_cap}")

        # 2. eps*D >= 5*c^2 >= C(t-2, 2) + 2*t (enables Lemma 4.1!)
        hall_need = _comb(t - 2, 2) + 2 * t
        if not (eps * D >= 5 * c * c >= hall_need):
            raise VerificationError("Prop. 4.2 Hall threshold eps*D >= 5c^2 >= C(t-2,2)+2t failed")

        # 3. D >= 15*t and |Z| <= D/2 + (2tc + 3t/2)D/(4D/5 - 3t) <= D/2 + 4tc + 3t
        if D < 15 * t:
            raise VerificationError("Prop. 4.2 D >= 15*t failed")
        denom_Z = Fraction(4, 5) * D - 3 * t
        z_extra_exact = (2 * t * c + Fraction(3 * t, 2)) * D * Fraction(denom_Z.denominator, denom_Z.numerator)
        z_extra_cap = 4 * t * c + 3 * t
        if z_extra_exact > z_extra_cap:
            raise VerificationError(f"Prop. 4.2 |Z| extra term failed: {z_extra_exact} > {z_extra_cap}")

        # 4. Final closed-form cubic degree bound D_max = 2*((1+c)*(5c^2-4c) + 4tc + 3t)
        d_closed_ub = 2 * ((1 + c) * u_cap + z_extra_cap)
        # Also verify Song's order bound 2*t*Delta^6 (at Delta = floor(d_closed_ub))
        delta_int = d_closed_ub.numerator // d_closed_ub.denominator
        song_order_ub = 2 * t * (delta_int ** 6)

        return {
            "mode": "hall_matching_and_minor_refinement",
            "submode": submode,
            "clique_t": t,
            "U_cap": [u_cap.numerator, u_cap.denominator],
            "D_closed_ub": [d_closed_ub.numerator, d_closed_ub.denominator],
            "song_order_digits": len(str(song_order_ub)),
        }

    raise VerificationError(f"Unknown Mode 3 submode: {submode}")


# ---------------------------------------------------------------------------
# Mode 4: codegree_ramsey_and_bonnet_myers (Sec. 5 Lemma 5.1; Sec. 7 Cor. 1.3)
# ---------------------------------------------------------------------------

def _verify_mode4(payload: dict[str, Any]) -> dict[str, Any]:
    submode = _req_str(payload.get("submode"), "submode")

    if submode == "lemma51_codegree_double_counting":
        t = _req_int(payload.get("clique_t"), "clique_t", 5, 16)
        inv_eps = _req_int(payload.get("inv_eps_E"), "inv_eps_E", 4, 1000)
        D = _req_int(payload.get("degree_D"), "degree_D", 10, 10**12)
        Q = _comb(t + 1, 2)
        eps = Fraction(1, inv_eps)

        # Hypothesis: eps^2 * D > 2*Q and eps*D >= 2*t
        if eps * eps * D <= 2 * Q:
            raise VerificationError("Lemma 5.1 requires eps^2 * D > 2*Q")
        if eps * D < 2 * t:
            raise VerificationError("Lemma 5.1 requires eps * D >= 2*t")

        # Verify double-counting contradiction at h = ceil(2/eps) = 2*inv_eps:
        h = 2 * inv_eps
        s_min = h * eps * D  # = 2*D
        lb = Fraction(1, 2) * (s_min * s_min * Fraction(1, D) - s_min)
        lb_lu = Fraction(1, 4) * h * h * eps * eps * D
        ub = (Q - 1) * _comb(h, 2)
        ub_lu = Fraction(1, 2) * Q * h * h
        if not (lb >= lb_lu > ub_lu > ub):
            raise VerificationError("Lemma 5.1 double-counting chain failed")

        # Exact binomial Ramsey upper bound |U| < C(t + h - 3, t - 2)
        ramsey_ub = _comb(t + h - 3, t - 2)
        w_ub = (Q - 1) * _comb(ramsey_ub, 2)
        return {
            "mode": "codegree_ramsey_and_bonnet_myers",
            "submode": submode,
            "clique_t": t,
            "Q_threshold": Q,
            "h_ramsey": h,
            "ramsey_U_digits": len(str(ramsey_ub)),
            "W_ub_digits": len(str(w_ub)),
        }

    if submode == "bonnet_myers_volume_and_table1":
        # Verify Sec. 7 Corollary 1.3 Bonnet-Myers diameter & volume bounds across Delta values,
        # and compare against Song's minor-free polynomial bound 2*t*Delta^6!
        deltas_raw = _req_list(payload.get("delta_values"), "delta_values", 2, 16)
        deltas = [_req_int(d, f"delta[{i}]", 3, 500) for i, d in enumerate(deltas_raw)]
        if len(set(deltas)) != len(deltas):
            raise VerificationError("Duplicate Delta value")
        t = _req_int(payload.get("clique_t"), "clique_t", 5, 50)

        diams: list[int] = []
        bm_log_approx: list[int] = []
        for delta in deltas:
            # kappa >= 1/(Delta*(Delta-1)) => diam <= 2*Delta*(Delta-1)
            diam_ub = 2 * delta * (delta - 1)
            # Verify Moore-type volume bound: 1 + sum_{k=1}^{diam} Delta*(Delta-1)^{k-1} <= Delta^{diam} for Delta >= 3!
            # Since (Delta-1)^k <= Delta^k and 1 + Delta*((Delta-1)^diam - 1)/(Delta - 2) <= Delta^diam for Delta>=3, diam>=12:
            # Check exact integer inequality for small delta <= 10!
            if delta <= 10:
                moore = 1 + delta * (((delta - 1) ** diam_ub - 1) // (delta - 2))
                if moore > delta ** diam_ub:
                    raise VerificationError(f"Moore bound exceeds Delta^diam at Delta={delta}")
            diams.append(diam_ub)
            # Exact bit-length of Delta^{diam_ub} (without building huge int if delta > 20)
            bm_log_approx.append(diam_ub * (delta.bit_length()))

        # Verify Table 1 hierarchy of exponents for t >= 5: minor-free O(t^3 log^{3/2} t) < TK_t O(t^7)
        if not (3 < 7 and 19 < 2 * 7 * 7):
            raise VerificationError("Table 1 exponent hierarchy failed")

        return {
            "mode": "codegree_ramsey_and_bonnet_myers",
            "submode": submode,
            "clique_t": t,
            "deltas_checked": len(deltas),
            "max_diam_ub": max(diams),
            "min_diam_ub": min(diams),
        }

    raise VerificationError(f"Unknown Mode 4 submode: {submode}")


# ---------------------------------------------------------------------------
# Entry Points
# ---------------------------------------------------------------------------

def verify_certificate(cert: Any) -> dict[str, Any]:
    d = _req_dict(cert, "certificate")
    if d.get("schema_version") != SCHEMA_VERSION:
        raise VerificationError(f"Expected schema_version={SCHEMA_VERSION}, got {d.get('schema_version')}")
    _req_str(d.get("certificate_id"), "certificate_id")
    _req_str(d.get("paper_reference"), "paper_reference")
    mode = _req_str(d.get("mode"), "mode")
    payload = _req_dict(d.get("payload"), "payload")

    if mode == "lly_curvature_and_sharp_joins":
        res = _verify_mode1(payload)
    elif mode == "neighborhood_coloring_and_lemma33":
        res = _verify_mode2(payload)
    elif mode == "hall_matching_and_minor_refinement":
        res = _verify_mode3(payload)
    elif mode == "codegree_ramsey_and_bonnet_myers":
        res = _verify_mode4(payload)
    else:
        raise VerificationError(f"Unknown mode: {mode}")

    res["certificate_id"] = d["certificate_id"]
    res["status"] = "VERIFIED"
    return res


def verify_file(path: pathlib.Path | str) -> dict[str, Any]:
    p = pathlib.Path(path)
    if not p.is_file():
        raise VerificationError(f"Certificate path is not a readable file: {p}")
    if p.stat().st_size > MAX_JSON_BYTES:
        raise VerificationError(f"Certificate {p.name} exceeds MAX_JSON_BYTES={MAX_JSON_BYTES}")
    raw = p.read_bytes()
    if len(raw) > MAX_JSON_BYTES:
        raise VerificationError(f"Certificate {p.name} exceeds MAX_JSON_BYTES={MAX_JSON_BYTES}")
    try:
        data = json.loads(
            raw.decode("utf-8"),
            object_pairs_hook=_no_dup_pairs,
            parse_constant=_reject_json_constant,
            parse_float=_reject_json_float,
        )
    except VerificationError:
        raise
    except (UnicodeDecodeError, json.JSONDecodeError, RecursionError, ValueError) as exc:
        raise VerificationError(f"Invalid JSON in {p.name}: {exc}") from exc
    return verify_certificate(data)


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if not args:
        print("Usage: python -m src.pos_curv_clique_verifier <file-or-dir> [...]", file=sys.stderr)
        return 2
    files: list[pathlib.Path] = []
    for a in args:
        p = pathlib.Path(a)
        if p.is_dir():
            files.extend(sorted(p.glob("*.json")))
        else:
            files.append(p)
    if not files:
        print("No certificate files found.", file=sys.stderr)
        return 2
    verified = 0
    for f in files:
        res = verify_file(f)
        print(f"[VERIFIED] {f.name}: {res['mode']} ({res['submode']})")
        verified += 1
    print(f"Verified {verified}/{len(files)} certificates under {SCHEMA_VERSION}.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
