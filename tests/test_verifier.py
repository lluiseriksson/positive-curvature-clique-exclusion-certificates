"""
Comprehensive unit, adversarial forgery, security, and zero-float AST audit tests
for POS-CURV-CLIQUE-CERT-1.0 (src/pos_curv_clique_verifier.py).
"""

from __future__ import annotations

import ast
import json
import pathlib
import sys

import pytest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from src.pos_curv_clique_verifier import MAX_JSON_BYTES, SCHEMA_VERSION, VerificationError, main, verify_certificate, verify_file

CERTS_DIR = ROOT / "certificates"
VERIFIER_PATH = ROOT / "src" / "pos_curv_clique_verifier.py"

CANONICAL_FILES = sorted(p.name for p in CERTS_DIR.glob("C*.json"))


def _load(name: str) -> dict:
    return json.loads((CERTS_DIR / name).read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------
# 1. Canonical 16-Certificate Verification + CLI
# ---------------------------------------------------------------------------

def test_canonical_count_is_16() -> None:
    assert len(CANONICAL_FILES) == 16


@pytest.mark.parametrize("fname", CANONICAL_FILES)
def test_canonical_certificate_verifies(fname: str) -> None:
    res = verify_file(CERTS_DIR / fname)
    assert res["status"] == "VERIFIED"
    assert res["certificate_id"] == fname.removesuffix(".json")


def test_cli_directory_mode_and_errors(tmp_path: pathlib.Path) -> None:
    assert main([str(CERTS_DIR)]) == 0
    assert main([]) == 2
    assert main([str(tmp_path)]) == 2


# ---------------------------------------------------------------------------
# 2. Zero-Float AST & Import Audit on Verifier Source
# ---------------------------------------------------------------------------

def test_verifier_has_zero_floats_no_truediv_no_math_numpy() -> None:
    src = VERIFIER_PATH.read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden_mods = {"math", "cmath", "numpy", "scipy", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            pytest.fail(f"Float literal found in verifier: {node.value}")
        if isinstance(node, ast.Div):
            pytest.fail("True division operator (/) found in verifier")
        if isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            pytest.fail("In-place true division (/=) found in verifier")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            pytest.fail("float() call found in verifier")
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name.split(".")[0] not in forbidden_mods
        if isinstance(node, ast.ImportFrom) and node.module:
            assert node.module.split(".")[0] not in forbidden_mods


# ---------------------------------------------------------------------------
# 3. Schema, Security, Duplicate-Key, Float-Literal & Bounds Hardening
# ---------------------------------------------------------------------------

def test_reject_wrong_schema_and_unknown_modes() -> None:
    c = _load("C01_octahedron_lly_and_lu_wang.json")
    c["schema_version"] = "BAD-1.0"
    with pytest.raises(VerificationError, match="schema_version"):
        verify_certificate(c)

    c2 = _load("C01_octahedron_lly_and_lu_wang.json")
    c2["mode"] = "bogus"
    with pytest.raises(VerificationError, match="Unknown mode"):
        verify_certificate(c2)

    for fn in (
        "C01_octahedron_lly_and_lu_wang.json",
        "C05_lemma23_rainbow_k5.json",
        "C09_lemma41_hall_matching_t5.json",
        "C13_lemma51_codegree_ramsey_t5.json",
    ):
        c3 = _load(fn)
        c3["payload"]["submode"] = "bogus_sub"
        with pytest.raises(VerificationError, match="Unknown Mode"):
            verify_certificate(c3)


def test_reject_float_nan_dup_oversize_dir_deep(tmp_path: pathlib.Path) -> None:
    p1 = tmp_path / "f.json"
    p1.write_text('{"x": 1.5}', encoding="utf-8")
    with pytest.raises(VerificationError, match="floating-point"):
        verify_file(p1)

    p2 = tmp_path / "n.json"
    p2.write_text('{"x": Infinity}', encoding="utf-8")
    with pytest.raises(VerificationError, match="non-finite"):
        verify_file(p2)

    p3 = tmp_path / "d.json"
    p3.write_text('{"a": 1, "a": 2}', encoding="utf-8")
    with pytest.raises(VerificationError, match="Duplicate JSON key"):
        verify_file(p3)

    p4 = tmp_path / "big.json"
    p4.write_bytes(b" " * (MAX_JSON_BYTES + 10))
    with pytest.raises(VerificationError, match="MAX_JSON_BYTES"):
        verify_file(p4)

    with pytest.raises(VerificationError, match="not a readable file"):
        verify_file(tmp_path)

    p5 = tmp_path / "deep.json"
    p5.write_text("[" * 5000 + "]" * 5000, encoding="utf-8")
    with pytest.raises(VerificationError, match="Invalid JSON"):
        verify_file(p5)


def test_reject_unreduced_rational_and_bool() -> None:
    c = _load("C05_lemma23_rainbow_k5.json")
    c["payload"]["eq1_rho"] = [2, 200]
    with pytest.raises(VerificationError, match="lowest terms"):
        verify_certificate(c)

    c2 = _load("C03_prop63_sharp_join_t5_n12.json")
    c2["payload"]["clique_t"] = True
    with pytest.raises(VerificationError, match="Expected integer"):
        verify_certificate(c2)


# ---------------------------------------------------------------------------
# 4. Mode 1 Adversarial Forgeries (LLY Duality & Sharp Joins)
# ---------------------------------------------------------------------------

def test_mode1a_rejects_non_lipschitz_dual_potential() -> None:
    c = _load("C01_octahedron_lly_and_lu_wang.json")
    c["payload"]["edge_certificates"][0]["potential"][3] = [5, 1]
    with pytest.raises(VerificationError, match="1-Lipschitz"):
        verify_certificate(c)


def test_mode1a_rejects_forged_marginal_coupling() -> None:
    c = _load("C01_octahedron_lly_and_lu_wang.json")
    c["payload"]["edge_certificates"][0]["coupling"][0][2] = [1, 4]
    with pytest.raises(VerificationError, match="marginals mismatch"):
        verify_certificate(c)


def test_mode1a_rejects_duplicate_edge_certificate() -> None:
    c = _load("C01_octahedron_lly_and_lu_wang.json")
    c["payload"]["edge_certificates"][1] = c["payload"]["edge_certificates"][0]
    with pytest.raises(VerificationError, match="Duplicate edge certificate"):
        verify_certificate(c)


def test_mode1b_exact_prop63_curvatures() -> None:
    r03 = verify_file(CERTS_DIR / "C03_prop63_sharp_join_t5_n12.json")
    assert r03["kappa_SS"] == [12, 11]
    assert r03["kappa_SI"] == [5, 11]
    r04 = verify_file(CERTS_DIR / "C04_prop63_sharp_join_t7_n20.json")
    assert r04["kappa_SS"] == [20, 19]
    assert r04["kappa_SI"] == [7, 19]


# ---------------------------------------------------------------------------
# 5. Mode 2 Adversarial Forgeries (Lemma 2.3 Rainbow & Lemma 3.3)
# ---------------------------------------------------------------------------

def test_mode2a_rejects_eq1_defect_ge_one() -> None:
    c = _load("C05_lemma23_rainbow_k5.json")
    c["payload"]["eq1_rho"] = [1, 10]
    with pytest.raises(VerificationError, match="defect sum"):
        verify_certificate(c)


def test_mode2a_rejects_color_collision_in_rainbow_clique() -> None:
    c = _load("C05_lemma23_rainbow_k5.json")
    # Set edge (0,1) and edge (0,2) to the same color (within clique {0,1,2} so clique-supported, but NOT rainbow!)
    for ce in c["payload"]["colored_edges"]:
        if ce[:2] == [0, 2]:
            ce[2] = 100
    with pytest.raises(VerificationError, match="Color collision"):
        verify_certificate(c)


def test_mode2a_rejects_non_clique_color_support() -> None:
    c = _load("C05_lemma23_rainbow_k5.json")
    # Remove edge (6,7) while keeping color 99 on (5,6) and (5,7) -> {5,6,7} is NOT a clique!
    c["payload"]["colored_edges"] = [ce for ce in c["payload"]["colored_edges"] if ce[:2] != [6, 7]]
    with pytest.raises(VerificationError, match="not a clique"):
        verify_certificate(c)


def test_mode2b_rejects_small_D() -> None:
    c = _load("C07_lemma33_canonical_t5_C32.json")
    c["payload"]["degree_D"] = 1000
    with pytest.raises(VerificationError, match="D >= 2B"):
        verify_certificate(c)


# ---------------------------------------------------------------------------
# 6. Mode 3 Adversarial Forgeries (Hall Matching & Prop. 4.2)
# ---------------------------------------------------------------------------

def test_mode3a_rejects_colliding_matched_pair() -> None:
    c = _load("C09_lemma41_hall_matching_t5.json")
    c["payload"]["W_records"][1]["matched_pair"] = c["payload"]["W_records"][0]["matched_pair"]
    c["payload"]["W_records"][1]["T_y"] = c["payload"]["W_records"][0]["T_y"]
    with pytest.raises(VerificationError, match="Hall injection failed"):
        verify_certificate(c)


def test_mode3a_rejects_density_exceeded() -> None:
    c = _load("C09_lemma41_hall_matching_t5.json")
    c["payload"]["edge_density_c"] = [1, 1]  # 9 > 1*6
    with pytest.raises(VerificationError, match="exceeds density bound"):
        verify_certificate(c)


def test_mode3b_rejects_c_below_t_minus_2() -> None:
    c = _load("C11_prop42_minor_free_t5_c3.json")
    c["payload"]["edge_density_c"] = [2, 1]
    with pytest.raises(VerificationError, match="c >= t - 2"):
        verify_certificate(c)


def test_mode3b_rejects_D_below_25_c3() -> None:
    c = _load("C11_prop42_minor_free_t5_c3.json")
    c["payload"]["degree_D"] = 500
    with pytest.raises(VerificationError, match="25\\*c\\^3"):
        verify_certificate(c)


# ---------------------------------------------------------------------------
# 7. Mode 4 Adversarial Forgeries (Codegree Ramsey & Bonnet-Myers)
# ---------------------------------------------------------------------------

def test_mode4a_rejects_eps2_D_le_2Q() -> None:
    c = _load("C13_lemma51_codegree_ramsey_t5.json")
    c["payload"]["degree_D"] = 2000  # (1/100)*2000 = 20 <= 2*15 = 30
    with pytest.raises(VerificationError, match="eps\\^2 \\* D > 2\\*Q"):
        verify_certificate(c)


def test_mode4b_rejects_duplicate_delta() -> None:
    c = _load("C15_cor13_bonnet_myers_small_delta.json")
    c["payload"]["delta_values"] = [3, 3, 5]
    with pytest.raises(VerificationError, match="Duplicate Delta"):
        verify_certificate(c)
