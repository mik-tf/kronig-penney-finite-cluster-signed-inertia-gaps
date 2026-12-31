# Signed finite-cluster inertia theorem for defect eigenvalues in every positive spectral gap of the one-dimensional Kronig-Penney comb

Michaël Perreault (ORCID 0009-0003-0017-7658), Independent researcher

Version 1.0.1, 2026-12-31.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25837421.svg)](https://doi.org/10.5281/zenodo.25837421)

(DOI: [10.5281/zenodo.25837421](https://doi.org/10.5281/zenodo.25837421))

An exact spectral-counting theorem, two-site parity-swapping classification, and high-gap dipole survival dichotomy for the one-dimensional repulsive Kronig-Penney comb (`alpha > 0`) perturbed by an arbitrary finite ordered integer cluster `{n_1 < n_2 < ... < n_K}` of signed delta defects with strengths `beta_1, ..., beta_K` in `R`.

## Main results

- **Exact finite-cluster inertia theorem (Theorem 1.1):** For every `alpha > 0`, every finite ordered integer cluster, every signed coupling tuple `beta`, and every positive spectral gap `m >= 1`, every discrete eigenvalue of `H_{alpha,beta}` in the `m`-th open gap `(m^2 pi^2, (k_{high}^{(m)})^2)` is simple, and the exact gap eigenvalue count equals the negative inertia `n_-(M_m)` of the symmetric tridiagonal matrix `M_m = \mathrm{diag}(beta_1, ..., beta_K) + c_m L`, where `L` is the weighted path Laplacian with edge conductances `1/(n_{i+1} - n_i)` and `c_m = (k_{high}^{(m)})^2 / alpha + alpha / 4`.
- **Equal-pair parity swapping and high-gap survival dichotomy (Theorem 1.2):** For equal-strength defects at distance `d`, gap `m` holds `0`, `1`, or `2` states across the exact thresholds `beta = 0` and `beta = -2 c_m / d`, with physical reflection parity `(-1)^{m d}` for the lower state when present (`beta < 0`). In general `K`-site clusters, `N_m` is nonincreasing in `m`; whenever `sum beta_i < 0` or `sum beta_i = 0` with `beta != 0` (exact zero-sum dipole/multipole trapping), `N_m >= 1` holds in every positive gap `m >= 1`, whereas `sum beta_i > 0` expels all states once `c_m > C_max`.

## Contents

- `kronig-penney-finite-cluster-signed-inertia-gaps.pdf` and `paper.md`: the research paper.
- `intro/`: a plain-language companion introduction (`intro.md`, `how-atomic-impurities-trap-quantum-waves-inside-every-crystal-band-gap.pdf`) and figure (`intro/figures/fig1_gap_trapping.pdf`).
- `figures/`: publication figures (`figures/fig1_resolvent_monotonicity.pdf`, `figures/fig2_k2_parity_and_dichotomy.pdf`).
- `lean/`: standalone Lean 4 (`v4.36.0` / Mathlib) proved library (`lean/KPClusterInertia/`, zero `sorry`) plus the seven-placeholder statement-audit template (`lean/Challenge.lean`) and `lean/AxiomsCheck.lean`.
- `code/`: zero-libm `Q96.96` fixed-point C99 interval certifier (`code/certify_kp_inertia.c`, `code/run_c99.sh`), SymPy + 50-digit `mpmath` verification (`code/verify.py`, `code/run_all.py`), and figure generation (`code/make_figures.py`, `code/requirements.txt`).
- `results/`: archived verification logs (`results/verify.txt`, `results/c99_gcc15.txt`, `results/c99_gcc13.txt`, `results/boundary_scan.txt`) and `results/SHA256SUMS`.
- `PROVENANCE.md`: timeline, unformalized-lemma inventory, and authorship record.

## Verification

With Lean 4 (`v4.36.0`), `gcc`, `objdump`, `nm`, and Python 3 (`numpy`, `sympy`, `mpmath`):

```bash
python3 -B code/run_all.py
(cd lean && lake build && lake env lean AxiomsCheck.lean && \
  for m in Defs KernelInverse PathLimit ClusterInertia; do
    lake env leanchecker KPClusterInertia.$m || exit 1
  done)
```

`code/run_all.py` runs `code/verify.py` (symbolic identities, 50-digit `mpmath` root counting, and `K = 2` parity swaps) and `bash code/run_c99.sh` (strict C99 `-O0 == -O2 == UBSan`, zero FMA, zero `libm`, and `--selftest` paired control + sabotage rejections). The Lean block builds and checks the zero-`sorry` library `KPClusterInertia` only; running `rode/math/bin/lean-challenge-check lean/Challenge.lean` separately verifies that the seven `sorry` placeholder signatures in `lean/Challenge.lean` match `KPClusterInertia`.

## Licenses

The manuscripts and figures are under CC BY 4.0 (`LICENSE-paper.md`). The code and Lean files are under the MIT license (`LICENSE`).
