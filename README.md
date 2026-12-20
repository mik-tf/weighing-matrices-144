# All Weighing Matrices of Order at Most 144

Concept DOI: https://doi.org/10.5281/zenodo.25026357

Finite computational order-closure and formal verification showing that a weighing matrix $W(n,k)$ ($n \times n$ matrix with entries in $\{0, 1, -1\}$ and $W W^{\mathsf T} = k I_n$) exists for every order $n \equiv 0 \pmod 4$ with $n \le 144$ and every weight $0 \le k \le n$.

## Main Results

- **Theorem 1 (All Weighing Matrices up to Order 144):** A $W(n,k)$ exists for every $n \equiv 0 \pmod 4$ with $n \le 144$ and every integer $0 \le k \le n$.
- **Five Open Orders Closed (`lean/GSW/Complete.lean`):** Orders $n \in \{116, 124, 132, 136, 140\}$ (653 pairs $(n,k)$ in total) are closed with 646 nonzero Goethals-Seidel quadruples (plus $k = 0$) and two Paley-type skew matrices ($W(140, 139)$ from Paley $q = 139$ and $W(136, 135)$ from the skew double of Paley $q = 67$), proved in Lean 4 with Mathlib (`weighing_five_orders_complete`, zero `sorry`, standard axioms only).
- **Exact Re-Check of $n \le 108$ (not formalized in Lean):** All 1512 matrices of the October 2026 preprint of Macías-Quintero (arXiv:2610.33976) for $4 \le n \le 108$ pass exact integer verification (`code/check_mq26.py`, `code/check_mq26.log`); orders 112, 120, 128, and 144 follow from Koukouvinos and Seberry (1993).
- **Classical Route Audit:** Testing all 653 pairs against direct sums, Kronecker products, Baumert-Hall arrays, Goethals-Seidel arrays of circulant weighing matrices, and Paley/Hadamard constructions leaves 194 pairs with no earlier classical route found (`code/novelty_audit.py`), including $W(140, 126)$.

## Repository Contents

- `paper.md` / `weighing-matrices-144.pdf`: Full research manuscript.
- `intro/intro.md` / `intro/balancing-scales-with-zeros.pdf`: Plain-language companion introduction.
- `code/gs_certificate.py`, `code/gs_crosscheck.py`, `code/check_witness.py`: Exact-integer Goethals-Seidel witness verifiers.
- `code/check_mq26.py`, `code/check_mq26.log`: Independent exact integer re-check of all 1512 matrices for $4 \le n \le 108$.
- `code/gs_sa.cpp`, `code/gs_sa_cuda.cu`: OpenMP and CUDA simulated annealing search programs.
- `code/novelty_audit.py`, `code/make_figures.py`: Classical route audit and figure generator (`figures/`).
- `data/gs-witnesses.txt`: Bundled Goethals-Seidel quadruples for all 646 witnesses at orders 116 to 140.
- `evidence/gs-certificate.json`, `evidence/gs-crosscheck.txt`: Saved exact verification outputs.
- `witnesses/gs6b/`, `witnesses/gs6c/`, `witnesses/gs6d/`, `witnesses/gs6e/`: Individual witness files.
- `lean/`: Lean 4 (`v4.36.0`) formalization with Mathlib (`lean/GSW/`, `lean/AxiomCheck.lean`) and `logs/m6f-lean/` verification logs.
- `results/gsz_bench.txt`: Single-core zero-profile filter benchmark log.

## Verification

```bash
python3 code/gs_certificate.py
python3 code/gs_crosscheck.py
python3 code/novelty_audit.py
cd lean && lake build && lake env lean AxiomCheck.lean
```

## License

- Research manuscripts and figures: CC BY 4.0 (`LICENSE-paper.md`).
- Verification scripts, search code, and Lean 4 formalization: MIT (`LICENSE`).
