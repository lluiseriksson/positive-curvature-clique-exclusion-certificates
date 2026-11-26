# Exact Primal-Dual Curvature and Constructive Lean 4 Certificates for Topological Clique Exclusion in Positively Curved Graphs

Independent companion verification artifact (`POS-CURV-CLIQUE-CERT-1.0`) for Linyuan Lu's preprint *"Topological Clique Exclusion in Positively Curved Graphs"* (`arXiv:2611.33694v1`, November 25, 2026), resolving Problem 4.1 of Song (2026).

## Contents
- `lean/PosCurvCliqueCert.lean`: 18 constructive Lean 4.35.0 theorems (0 `sorry`, 0 custom axioms, 0 `Classical.choice`, 0 Mathlib) formalizing Proposition 6.3 sharpness, Lemma 2.3 rainbow union bounds, Lemmas 3.1--3.3 neighborhood expansion and defect budgets, Lemma 4.1 Hall-matching minimality, Proposition 4.2 minor-free cubic closure, Lemma 5.1 codegree-Ramsey double counting, and Corollary 1.3 Bonnet--Myers diameter bounds.
- `src/pos_curv_clique_verifier.py`: Strictly zero-floating-point Python verifier over exact $\mathbb{Z}$ and $\mathbb{Q}$ checking exact Lin--Lu--Yau curvature via primal-dual Kantorovich strong duality, Lu--Wang test-set inequalities, clique-supported rainbow colorings, Hall-matched lifted graphs, Proposition 4.2 exact rational closure, and codegree-Ramsey / Bonnet--Myers bounds.
- `certificates/C01..C16`: 16 canonical JSON certificates verified deterministically.
- `tests/test_verifier.py`: Unit, adversarial forgery, security, and zero-float AST audit tests.
- `paper/main.pdf`: 4-page companion verification manuscript.

## Quick Verification
```bash
cd lean && lake build
cd ..
python -m src.pos_curv_clique_verifier certificates
pytest -q
```

## Licensing & Attribution
Code, Lean 4 formalization, and JSON certificates: MIT License. Manuscript and figures: CC-BY-4.0. All primary mathematical theorems belong to Linyuan Lu (`arXiv:2611.33694v1`).
