"""
Generate the 16 canonical POS-CURV-CLIQUE-CERT-1.0 certificates (C01..C16) for
paper78-positive-curvature-clique-exclusion-certificates and verify every single one.
"""

from __future__ import annotations

import json
import pathlib
import sys
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from src.pos_curv_clique_verifier import SCHEMA_VERSION, verify_file

CERTS_DIR = ROOT / "certificates"


def _r(num: int, den: int = 1) -> list[int]:
    f = Fraction(num, den)
    return [f.numerator, f.denominator]


def _complete_graph_cert(n: int) -> tuple[list[list[int]], list[dict]]:
    """Exact primal-dual LLY certificates for all edges of K_n (kappa = n/(n-1))."""
    edges: list[list[int]] = []
    ecerts: list[dict] = []
    for x in range(n):
        for y in range(x + 1, n):
            edges.append([x, y])
            coup = [
                [x, x, _r(1, 2 * (n - 1))],
                [y, y, _r(1, 2 * (n - 1))],
                [x, y, _r(n - 2, 2 * (n - 1))],
            ]
            for z in range(n):
                if z != x and z != y:
                    coup.append([z, z, _r(1, 2 * (n - 1))])
            pot = [_r(0) if i == x else (_r(1) if i == y else _r(1, 2)) for i in range(n)]
            ecerts.append({"x": x, "y": y, "coupling": coup, "potential": pot})
    return edges, ecerts


def _octahedron_cert() -> tuple[int, list[list[int]], list[dict]]:
    """
    Exact primal-dual LLY certificates for all 12 edges of the octahedron K_{2,2,2} (n=6, 4-regular)!
    Antipodal pairs: (0,1), (2,3), (4,5). Every edge xy has 2 common neighbors and 1 opposite vertex per endpoint
    (the opposite of x is adjacent to y, and opposite of y is adjacent to x!).
    For edge (x, y) with antipodes x', y' and common neighbors c1, c2:
    - m_x^{1/2}: x=1/2, y=1/8, c1=1/8, c2=1/8, y'=1/8
    - m_y^{1/2}: y=1/2, x=1/8, c1=1/8, c2=1/8, x'=1/8
    Wait: d(y', x') = 1 (they are adjacent since not antipodal!!).
    So transport plan:
      - x->x (1/8, d=0), y->y (1/8, d=0), c1->c1 (1/8, d=0), c2->c2 (1/8, d=0)
      - x->y (3/8, d=1), y'->x' (1/8, d=1)
      Total W_1 = 4/8 = 1/2 => kappa = 2*(1 - 1/2) = 1!!
    Dual 1-Lipschitz potential: f(x)=0, f(y)=1, f(c1)=1/2, f(c2)=1/2, f(y')=0, f(x')=1!
    Wait: check |f(u)-f(v)|<=1 on all edges:
      y' is NOT adjacent to y (antipodal), x' is NOT adjacent to x (antipodal)!
      Neighbors of y' are {x, c1, c2, x'}: diffs |0-0|=0, |0-1/2|=1/2, |0-1|=1! VALID 1-LIPSCHITZ!
      Delta f(x) = (1/4)*(1 + 1/2 + 1/2 + 0) = 1/2; Delta f(y) = (1/4)*(-1 - 1/2 - 1/2 + 0) = -1/2;
      Delta f(x) - Delta f(y) = 1 == kappa_lb! STRONG DUALITY!
    """
    n = 6
    antipode = {0: 1, 1: 0, 2: 3, 3: 2, 4: 5, 5: 4}
    edges: list[list[int]] = []
    ecerts: list[dict] = []
    for x in range(n):
        for y in range(x + 1, n):
            if antipode[x] == y:
                continue
            edges.append([x, y])
            xp = antipode[x]
            yp = antipode[y]
            commons = [z for z in range(n) if z not in (x, y, xp, yp)]
            coup = [
                [x, x, _r(1, 8)],
                [y, y, _r(1, 8)],
                [x, y, _r(3, 8)],
                [yp, xp, _r(1, 8)],
            ]
            for c in commons:
                coup.append([c, c, _r(1, 8)])
            pot = []
            for i in range(n):
                if i == x or i == yp:
                    pot.append(_r(0))
                elif i == y or i == xp:
                    pot.append(_r(1))
                else:
                    pot.append(_r(1, 2))
            ecerts.append({"x": x, "y": y, "coupling": coup, "potential": pot})
    return n, edges, ecerts


def build_certificates() -> list[tuple[str, dict]]:
    certs: list[tuple[str, dict]] = []

    # ------------------------------------------------------------------
    # Mode 1a: exact_lly_and_lu_wang_test (Sec. 2 Kantorovich & Lemma 2.2)
    # ------------------------------------------------------------------
    n_oct, e_oct, c_oct = _octahedron_cert()
    certs.append((
        "C01_octahedron_lly_and_lu_wang.json",
        {
            "schema_version": SCHEMA_VERSION,
            "certificate_id": "C01_octahedron_lly_and_lu_wang",
            "paper_reference": "Lu (arXiv:2611.33694v1), Sec. 2 LLY Duality & Lemma 2.2 on Octahedron K_{2,2,2}",
            "mode": "lly_curvature_and_sharp_joins",
            "payload": {
                "submode": "exact_lly_and_lu_wang_test",
                "num_vertices": n_oct,
                "edges": e_oct,
                "edge_certificates": c_oct,
            },
        },
    ))

    e_k6, c_k6 = _complete_graph_cert(6)
    certs.append((
        "C02_complete_k6_lly_and_lu_wang.json",
        {
            "schema_version": SCHEMA_VERSION,
            "certificate_id": "C02_complete_k6_lly_and_lu_wang",
            "paper_reference": "Lu (arXiv:2611.33694v1), Sec. 2 LLY Duality & Lemma 2.2 on K_6 (kappa=6/5)",
            "mode": "lly_curvature_and_sharp_joins",
            "payload": {
                "submode": "exact_lly_and_lu_wang_test",
                "num_vertices": 6,
                "edges": e_k6,
                "edge_certificates": c_k6,
            },
        },
    ))

    # ------------------------------------------------------------------
    # Mode 1b: sharp_join_graphs_prop63 (Sec. 6 Prop. 6.3 K_{t-1} join E_{n-t+1})
    # ------------------------------------------------------------------
    certs.append((
        "C03_prop63_sharp_join_t5_n12.json",
        {
            "schema_version": SCHEMA_VERSION,
            "certificate_id": "C03_prop63_sharp_join_t5_n12",
            "paper_reference": "Lu (arXiv:2611.33694v1), Sec. 6 Prop. 6.3 K_4 join E_8 (t=5, n=12)",
            "mode": "lly_curvature_and_sharp_joins",
            "payload": {
                "submode": "sharp_join_graphs_prop63",
                "clique_t": 5,
                "num_vertices_n": 12,
            },
        },
    ))

    certs.append((
        "C04_prop63_sharp_join_t7_n20.json",
        {
            "schema_version": SCHEMA_VERSION,
            "certificate_id": "C04_prop63_sharp_join_t7_n20",
            "paper_reference": "Lu (arXiv:2611.33694v1), Sec. 6 Prop. 6.3 K_6 join E_14 (t=7, n=20)",
            "mode": "lly_curvature_and_sharp_joins",
            "payload": {
                "submode": "sharp_join_graphs_prop63",
                "clique_t": 7,
                "num_vertices_n": 20,
            },
        },
    ))

    # ------------------------------------------------------------------
    # Mode 2a: rainbow_kt_clique_coloring (Sec. 2 Lemma 2.3 Eq. (1) + Rainbow K_t)
    # ------------------------------------------------------------------
    # C05: t=5, K_8 with clique-supported edge colors (colors 100..127 all distinct, plus a shared color on a K_3 outside!)
    ce05: list[list[int]] = []
    col_id = 100
    for u in range(8):
        for v in range(u + 1, 8):
            # Put shared color 99 on K_3 {5, 6, 7} (supporting clique of size 3!)
            if u >= 5 and v >= 5:
                ce05.append([u, v, 99])
            else:
                ce05.append([u, v, col_id])
                col_id += 1
    certs.append((
        "C05_lemma23_rainbow_k5.json",
        {
            "schema_version": SCHEMA_VERSION,
            "certificate_id": "C05_lemma23_rainbow_k5",
            "paper_reference": "Lu (arXiv:2611.33694v1), Sec. 2 Lemma 2.3 Eq. (1) & Rainbow K_5",
            "mode": "neighborhood_coloring_and_lemma33",
            "payload": {
                "submode": "rainbow_kt_clique_coloring",
                "clique_t": 5,
                "eq1_n": 500,
                "eq1_rho": _r(1, 100),
                "eq1_sigma": _r(1, 100),
                "graph_n": 8,
                "colored_edges": ce05,
                "rainbow_clique": [0, 1, 2, 3, 4],
            },
        },
    ))

    # C06: t=6, K_10 with two clique-supported multi-edge colors on {6,7,8,9} and {0,6,7}? Wait: keep disjoint on {6,7,8,9}
    ce06: list[list[int]] = []
    col_id = 200
    for u in range(10):
        for v in range(u + 1, 10):
            if u >= 6 and v >= 6:
                ce06.append([u, v, 199])
            else:
                ce06.append([u, v, col_id])
                col_id += 1
    certs.append((
        "C06_lemma23_rainbow_k6.json",
        {
            "schema_version": SCHEMA_VERSION,
            "certificate_id": "C06_lemma23_rainbow_k6",
            "paper_reference": "Lu (arXiv:2611.33694v1), Sec. 2 Lemma 2.3 Eq. (1) & Rainbow K_6",
            "mode": "neighborhood_coloring_and_lemma33",
            "payload": {
                "submode": "rainbow_kt_clique_coloring",
                "clique_t": 6,
                "eq1_n": 1000,
                "eq1_rho": _r(1, 200),
                "eq1_sigma": _r(1, 200),
                "graph_n": 10,
                "colored_edges": ce06,
                "rainbow_clique": [0, 1, 2, 3, 4, 5],
            },
        },
    ))

    # ------------------------------------------------------------------
    # Mode 2b: lemma31_32_33_parameters (Sec. 3 Lemmas 3.1-3.3 & Sec. 6 Lemmas 6.1-6.2)
    # ------------------------------------------------------------------
    certs.append((
        "C07_lemma33_canonical_t5_C32.json",
        {
            "schema_version": SCHEMA_VERSION,
            "certificate_id": "C07_lemma33_canonical_t5_C32",
            "paper_reference": "Lu (arXiv:2611.33694v1), Sec. 3 Lemmas 3.1-3.3 at t=5, C=32",
            "mode": "neighborhood_coloring_and_lemma33",
            "payload": {
                "submode": "lemma31_32_33_parameters",
                "clique_t": 5,
                "const_C": 32,
                "B_size": 1000,
                "degree_D": 8000,
            },
        },
    ))

    certs.append((
        "C08_lemma33_scaled_t8_C48.json",
        {
            "schema_version": SCHEMA_VERSION,
            "certificate_id": "C08_lemma33_scaled_t8_C48",
            "paper_reference": "Lu (arXiv:2611.33694v1), Sec. 3 Lemmas 3.1-3.3 at t=8, C=48",
            "mode": "neighborhood_coloring_and_lemma33",
            "payload": {
                "submode": "lemma31_32_33_parameters",
                "clique_t": 8,
                "const_C": 48,
                "B_size": 5000,
                "degree_D": 40000,
            },
        },
    ))

    # ------------------------------------------------------------------
    # Mode 3a: hall_matching_lifted_graph (Sec. 4 Lemma 4.1)
    # ------------------------------------------------------------------
    # C09: t=5 (|T_y|=3), |U|=6, 9 vertices in W matched to 9 distinct edges of K_{3,3} on U (e(H)=9 <= 3*6)!
    w_recs09 = []
    pairs09 = [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]
    for idx, (u, v) in enumerate(pairs09):
        third = (u + 1) % 3
        w_recs09.append({"w_id": 10 + idx, "T_y": [u, v, third], "matched_pair": [u, v]})
    certs.append((
        "C09_lemma41_hall_matching_t5.json",
        {
            "schema_version": SCHEMA_VERSION,
            "certificate_id": "C09_lemma41_hall_matching_t5",
            "paper_reference": "Lu (arXiv:2611.33694v1), Sec. 4 Lemma 4.1 Hall Matching (t=5, |U|=6, |W|=9)",
            "mode": "hall_matching_and_minor_refinement",
            "payload": {
                "submode": "hall_matching_lifted_graph",
                "clique_t": 5,
                "U_size": 6,
                "edge_density_c": _r(3, 1),
                "W_records": w_recs09,
            },
        },
    ))

    # C10: t=6 (|T_y|=4), |U|=8, 12 vertices in W matched to 12 distinct edges of Q_3 cube on U (K_5-minor-free? planar!)
    cube_edges = [
        (0, 1), (1, 2), (2, 3), (3, 0),
        (4, 5), (5, 6), (6, 7), (7, 4),
        (0, 4), (1, 5), (2, 6), (3, 7),
    ]
    w_recs10 = []
    for idx, (u, v) in enumerate(cube_edges):
        others = [z for z in range(8) if z != u and z != v][:2]
        w_recs10.append({"w_id": 20 + idx, "T_y": [u, v, others[0], others[1]], "matched_pair": [u, v]})
    certs.append((
        "C10_lemma41_hall_matching_t6_cube.json",
        {
            "schema_version": SCHEMA_VERSION,
            "certificate_id": "C10_lemma41_hall_matching_t6_cube",
            "paper_reference": "Lu (arXiv:2611.33694v1), Sec. 4 Lemma 4.1 Hall Matching onto Q_3 (t=6, |U|=8, |W|=12)",
            "mode": "hall_matching_and_minor_refinement",
            "payload": {
                "submode": "hall_matching_lifted_graph",
                "clique_t": 6,
                "U_size": 8,
                "edge_density_c": _r(4, 1),
                "W_records": w_recs10,
            },
        },
    ))

    # ------------------------------------------------------------------
    # Mode 3b: prop42_minor_free_algebra (Sec. 4 Prop. 4.2 & Thm. 1.1(c))
    # ------------------------------------------------------------------
    certs.append((
        "C11_prop42_minor_free_t5_c3.json",
        {
            "schema_version": SCHEMA_VERSION,
            "certificate_id": "C11_prop42_minor_free_t5_c3",
            "paper_reference": "Lu (arXiv:2611.33694v1), Sec. 4 Prop. 4.2 (t=5, c=3, D>=675)",
            "mode": "hall_matching_and_minor_refinement",
            "payload": {
                "submode": "prop42_minor_free_algebra",
                "clique_t": 5,
                "edge_density_c": _r(3, 1),
                "degree_D": 700,
            },
        },
    ))

    certs.append((
        "C12_prop42_minor_free_t10_c12.json",
        {
            "schema_version": SCHEMA_VERSION,
            "certificate_id": "C12_prop42_minor_free_t10_c12",
            "paper_reference": "Lu (arXiv:2611.33694v1), Sec. 4 Prop. 4.2 (t=10, c=12, D>=43200)",
            "mode": "hall_matching_and_minor_refinement",
            "payload": {
                "submode": "prop42_minor_free_algebra",
                "clique_t": 10,
                "edge_density_c": _r(12, 1),
                "degree_D": 45000,
            },
        },
    ))

    # ------------------------------------------------------------------
    # Mode 4a: lemma51_codegree_double_counting (Sec. 5 Lemma 5.1)
    # ------------------------------------------------------------------
    certs.append((
        "C13_lemma51_codegree_ramsey_t5.json",
        {
            "schema_version": SCHEMA_VERSION,
            "certificate_id": "C13_lemma51_codegree_ramsey_t5",
            "paper_reference": "Lu (arXiv:2611.33694v1), Sec. 5 Lemma 5.1 Codegree Ramsey (t=5, E=10)",
            "mode": "codegree_ramsey_and_bonnet_myers",
            "payload": {
                "submode": "lemma51_codegree_double_counting",
                "clique_t": 5,
                "inv_eps_E": 10,
                "degree_D": 4000,
            },
        },
    ))

    certs.append((
        "C14_lemma51_codegree_ramsey_t7.json",
        {
            "schema_version": SCHEMA_VERSION,
            "certificate_id": "C14_lemma51_codegree_ramsey_t7",
            "paper_reference": "Lu (arXiv:2611.33694v1), Sec. 5 Lemma 5.1 Codegree Ramsey (t=7, E=20)",
            "mode": "codegree_ramsey_and_bonnet_myers",
            "payload": {
                "submode": "lemma51_codegree_double_counting",
                "clique_t": 7,
                "inv_eps_E": 20,
                "degree_D": 25000,
            },
        },
    ))

    # ------------------------------------------------------------------
    # Mode 4b: bonnet_myers_volume_and_table1 (Sec. 7 Corollary 1.3 & Table 1)
    # ------------------------------------------------------------------
    certs.append((
        "C15_cor13_bonnet_myers_small_delta.json",
        {
            "schema_version": SCHEMA_VERSION,
            "certificate_id": "C15_cor13_bonnet_myers_small_delta",
            "paper_reference": "Lu (arXiv:2611.33694v1), Sec. 7 Cor. 1.3 Bonnet-Myers Moore Check (Delta=3..10)",
            "mode": "codegree_ramsey_and_bonnet_myers",
            "payload": {
                "submode": "bonnet_myers_volume_and_table1",
                "clique_t": 5,
                "delta_values": [3, 4, 5, 6, 8, 10],
            },
        },
    ))

    certs.append((
        "C16_cor13_bonnet_myers_planar_and_large.json",
        {
            "schema_version": SCHEMA_VERSION,
            "certificate_id": "C16_cor13_bonnet_myers_planar_and_large",
            "paper_reference": "Lu (arXiv:2611.33694v1), Sec. 7 Cor. 1.3 & Table 1 (Delta=9,17,50,200)",
            "mode": "codegree_ramsey_and_bonnet_myers",
            "payload": {
                "submode": "bonnet_myers_volume_and_table1",
                "clique_t": 8,
                "delta_values": [9, 17, 50, 100, 200],
            },
        },
    ))

    return certs


def main() -> int:
    CERTS_DIR.mkdir(parents=True, exist_ok=True)
    certs = build_certificates()
    for fname, obj in certs:
        out_path = CERTS_DIR / fname
        out_path.write_text(json.dumps(obj, indent=2) + "\n", encoding="utf-8")
        res = verify_file(out_path)
        print(f"[OK] {fname}: {res}")
    print(f"Generated and verified {len(certs)} certificates in {CERTS_DIR}.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
