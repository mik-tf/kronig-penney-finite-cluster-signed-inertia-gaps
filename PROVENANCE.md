# Provenance

Paper: "Signed finite-cluster inertia theorem for defect eigenvalues in every positive spectral gap of the one-dimensional Kronig-Penney comb", author Michaël Perreault. Dates are local time (UTC-5). Commits are those of the research repository.

Author model family: Gemini (Google)
Referee model family: ChatGPT (OpenAI)
Priority auditor model family: ChatGPT (OpenAI)

## Timeline

| Date | Step | Commit |
|---|---|---|
| 2026-12-30 | Literature and Zulip archive scans (six-source API sweep and static Lean Zulip archive through 2026-10-25) and adversarial boundary-hypothesis scan (`results/boundary_scan.txt`). | the commits that add this folder |
| 2026-12-30 | Standalone Lean 4 (`v4.36.0` / Mathlib) formalization (`lean/KPClusterInertia/` with zero `sorry` and standard axioms only, checked by `lake build`, `lean/AxiomsCheck.lean`, and per-module `leanchecker`, plus compact statement template `lean/Challenge.lean` verified by `lean-challenge-check`). | the commits that add this folder |
| 2026-12-30 | Zero-libm `Q96.96` fixed-point C99 interval certifier (`code/certify_kp_inertia.c`, `code/run_c99.sh`, `-O0 == -O2 == UBSan` across GCC 15.2.0 and GCC 13.3.0, zero FMA, zero `libm`, 12 clusters, `K = 2` and `\alpha = 3\pi` boundary/overlap checks, decimal-printer regressions, and 3 sabotage tests, plus standalone `-fsanitize=undefined,address` verification) and SymPy / 50-digit `mpmath` cross-checks (`code/verify.py`, `code/run_all.py`). | the commits that add this folder |
| 2026-12-30 | Manuscript (`paper.md`), companion introduction (`intro/intro.md`), publication figures (`code/make_figures.py`), independent hostile ChatGPT (OpenAI) referee audit and priority audit, writing review, and `results/SHA256SUMS`. | the commits that add this folder |

## Unformalized-Prose Lemma Inventory

The standalone Lean 4 library (`lean/KPClusterInertia/`, matched to `lean/Challenge.lean`) formalizes the seven finite-dimensional algebraic, quadratic-form limit, $K = 2$ inertia, and survival/cutoff propositions. All remaining continuum and finite-dimensional prose steps in Sections 2 and 3 were audited by the independent referee family ChatGPT (OpenAI) and cross-checked on sampled cases where applicable (`code/verify.py`, `code/certify_kp_inertia.c`):

| Prose result | Location | Status | Reason omitted from Lean | Referee family & cross-check |
|---|---|---|---|---|
| Exact sine-interpolation and $L^2(\mathbb{R}) \leftrightarrow \ell^2(\mathbb{Z})$ equivalence | Section 2.1 | cited/adapted (`AGHH05`) | Continuum Sobolev $H^1(\mathbb{R})$ jump conditions for Dirac delta combs are not wrapped in Mathlib | ChatGPT (OpenAI); secular root polishing on conjugated `R(k)^{-1} + \mathrm{diag}(\beta)` (`results/verify.txt`) |
| Gap-edge existence, sign change, and $k_{\mathrm{high}}^{(m+1)} - k_{\mathrm{high}}^{(m)} > \pi/2$ spacing | Lemma 2.1 | new (extends `AGHH05` Sec. III.2.3) | Transcendental root existence and mean-value spacing proved in prose; Lean proves `gap_stiffness_identity` conditionally | ChatGPT (OpenAI); 75-step C99 bisection and strong-barrier width/spacing checks (`alpha = 3*pi, 10`) |
| Exponential-kernel inverse strict off-diagonal signs, positivity, and matrix polarization $(2\sinh h)B_h \to L$ | Lemma 2.2 | cited/adapted (`RP95` + standard polarization) | Lean proves matrix inverse, tridiagonal zeros, and pointwise quadratic-form limit | ChatGPT (OpenAI); exact SymPy $K = 4$ inverse and limit (`results/verify.txt`) |
| Unperturbed comb resolvent analyticity and $dR(k)/dk \succ 0$ | Section 2.3 | cited/adapted (`AGHH05` / standard resolvent calculus) | Infinite-dimensional resolvent quadratic-form derivative $(H_{\alpha,0} - E)^{-2}$ on $L^2(\mathbb{R})$ | ChatGPT (OpenAI); 250-point ordered-eigenvalue monotonicity checks of $R(k)^{-1} + \mathrm{diag}(\beta)$ across $m = 1 \dots 4$ (`results/verify.txt`) |
| Hellmann-Feynman branch strict monotonicity $\mu_j'(k) < 0$, open-gap root count $N_m = n_-(M_m)$, and bounded non-$L^2$ threshold state at $k_{\mathrm{high}}^{(m)}$ | Section 2.3 (Proof of Theorem 1.1) | new | Real-analytic simple-eigenvalue perturbation branch tracking and distributional boundary state | ChatGPT (OpenAI); 15 main cases + $k_{\mathrm{high}}^{(1)} - 10^{-12}$ check (`results/verify.txt`), 12 C99 clusters + 3 `K = 2` boundary checks (`results/c99_gcc15.txt`) |
| Equal-pair physical reflection parity $\sigma_{\mathrm{phys}}^{(1)} = (-1)^{md}$ | Section 3.1 ($K = 2$ parity) | new | Midpoint reflection invariance on $H^1(\mathbb{R})$ eigenfunctions | ChatGPT (OpenAI); verified on 5 even/odd $md$ configurations in `code/verify.py` (`results/verify.txt`) |
| Cross-gap Loewner monotonicity, eventual $N_m = 1$ uniqueness, and explicit $m$-index cutoff bound | Section 3.2 (Proof of Theorem 1.2) | new | Lean proves existence of a negative witness and existential cutoff $C$; Loewner interlacing and explicit $m$ bound proved in prose | ChatGPT (OpenAI); dipole/multipole and positive-sum escape trajectories (`results/verify.txt`, `results/c99_gcc15.txt`) |

## Cross-Family Adversarial Priority Audit

Priority auditor model family: ChatGPT (OpenAI)
An independent cross-family priority audit by ChatGPT (OpenAI) inspected the full proof bodies and intermediate estimates (not merely titles, abstracts, or keyword searches) of `AGHH` (1988 first edition Ch. II.2 and Ch. III.2.6, together with Johannes F. Brasche's signed review Zbl 1078.81003, hosted by H. Holden, of Exner's 2005 appendix; exact 2005 printing text not directly verified), Goloschapova and Oridoroga (`GO10`, Sec. 3.2, Theorem 3.8, eq. 3.17), `Kas72`, `Gla19` (and arXiv:1702.05111), `Kuc16`, and `RP95`, plus the abstract/metadata of `GS93`. The audit confirmed that the non-uniform exponential inverse is prior art (`RP95`) and the free-line ($\alpha = 0$) signed count $\mathrm{diag}(\beta) + L$ is proved in `GO10`, whereas no prior statement was found in the inspected sources combining arbitrary signed on-site clusters, every positive periodic spectral gap $m \ge 1$, the exact periodic stiffness $c_m = (k_{\mathrm{high}}^{(m)})^2/\alpha + \alpha/4$, the equal-pair $(-1)^{md}$ physical parity swap, and the periodic zero-sum dipole survival dichotomy.

## Authorship

- Named author: Michaël Perreault, ORCID 0009-0003-0017-7658.
- AI tools were used under the author's direction, as described in the paper (`Gemini (Google)`, `ChatGPT (OpenAI)`, and `Qwen (Alibaba)`). None of them is a named author.
- Prior work by others is cited in the paper.
