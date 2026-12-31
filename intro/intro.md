---
title: "How Atomic Impurities Trap Quantum Waves Inside Every Crystal Band Gap"
author: "Michaël Perreault"
description: "A plain-English companion to the signed finite-cluster inertia theorem for defect bound states in every positive spectral gap of the one-dimensional Kronig-Penney crystal lattice."
date: "2026-12-31"
format: "article"
toc: false
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "How atomic impurities trap quantum waves in band gaps"
header-includes:
  - |
    ```{=latex}
    \usepackage{float}\floatplacement{figure}{H}
    ```
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** In a periodic crystal, allowed energy bands alternate with forbidden positive spectral gaps where a passing particle cannot propagate, yet localized atomic impurities can pin bound states inside every gap. We explain in plain terms how an exact matrix rule replaces the infinite-line Kronig-Penney differential equation by the negative eigenvalue count of an explicit tridiagonal matrix combining impurity strengths with an inverse-spacing path Laplacian, why an equal-strength pair of impurities at odd lattice separation swaps spatial parity across successive gaps, and why an exact zero-sum dipole traps a bound state in every positive gap without escaping. This companion text introduces the accompanying mathematical-physics research paper on Kronig-Penney defect clusters.

**Keywords.** Kronig-Penney model, crystal band gaps, impurity bound states, negative inertia, weighted path Laplacian, dipole trapping.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25837421](https://doi.org/10.5281/zenodo.25837421). Preprint. CC BY 4.0.*

In a perfectly periodic crystal, a quantum particle such as an electron moves freely only within certain allowed energy bands, while forbidden energy intervals known as band gaps block propagation completely. When a few foreign atoms disturb the crystal at discrete lattice sites, localized wavefunctions can become pinned inside those forbidden gaps. Whether a cluster of attractive and repulsive impurities creates zero, one, or several bound states in a given band gap depends subtly on the gap index, the spacings between impurities, and the signs of their couplings.

# From a single impurity to a signed cluster {#sec.intro_gap}

In the classical one-dimensional Kronig-Penney model, repulsive barriers of strength $\alpha > 0$ sit at every integer site $n \in \mathbb{Z}$, opening spectral gaps $(m^2 \pi^2, (k_{\mathrm{high}}^{(m)})^2)$ for every $m \ge 1$ where $|\Delta(k)| = |2\cos k + \alpha \sin k / k| > 2$.

Kasamanyan [Kas72] wrote the single-impurity ($K=1$) Green's function equation, Albeverio, Gesztesy, Høegh-Krohn, and Holden [AGHH05] proved the upper bound of at most $K$ states per gap and the $K=1$ sign rule, Goloschapova and Oridoroga [GO10] proved the free-line ($\alpha = 0$) negative-spectrum count $n_-(\mathrm{diag}(\beta) + L)$ via boundary triplets, and Glasser [Gla19] wrote the two-impurity determinant. We found no prior closed-form rule in the sources we examined counting bound states in every positive gap $m \ge 1$ for an arbitrary finite cluster $n_1 < \dots < n_K$ with mixed-sign strengths $\beta_1, \dots, \beta_K \in \mathbb{R}$.

# The finite-matrix inertia rule {#sec.inertia_rule}

The main theorem replaces the full differential equation on the real line with a $K \times K$ symmetric tridiagonal matrix. Between integer barriers, the wavefunction is an exact sine wave, and its values at the $K$ defect sites satisfy a secular equation involving a positive-definite exponential kernel. Inverting that kernel explicitly via Rybicki and Press [RP95] yields the tridiagonal matrix $R(k)^{-1}$, which converges cleanly at the upper band edge $k_{\mathrm{high}}^{(m)}$ to $c_m L$, where $L$ is a weighted path Laplacian with conductances $g_i = 1/(n_{i+1} - n_i)$.

Inside gap $m$, the exact count of bound-state eigenvalues $N_m(\alpha, \beta)$ equals the number of strictly negative eigenvalues of the matrix
$$M_m = \mathrm{diag}(\beta_1, \dots, \beta_K) + c_m L, \qquad c_m = \frac{(k_{\mathrm{high}}^{(m)})^2}{\alpha} + \frac{\alpha}{4}.$$
Every gap state is simple, and any zero eigenvalue of $M_m$ corresponds to a bounded non-square-integrable edge solution at $k_{\mathrm{high}}^{(m)}$ rather than an $L^2(\mathbb{R})$ bound state inside the open gap. Figure \ref{fig.intro_trapping} illustrates the Bloch discriminant $\Delta(k)$, the pinned defect states inside gaps $m = 1$ and $m = 2$, and the contrast between persistent dipole trapping and positive-sum escape.

![Bloch discriminant $\Delta(k)$ for $\alpha = 3.5$ with bands (blue), gaps (orange), and mixed-sign pinned states (red), alongside $\lambda_1(M_m)$ across $m = 1 \dots 6$ contrasting persistent dipole trapping with positive-sum escape.](figures/fig1_gap_trapping.pdf){#fig.intro_trapping}

<!-- audio-description
Two-panel explanatory figure. Panel (a) plots the Bloch discriminant Delta(k) = 2 cos(k) + alpha sin(k)/k for alpha = 3.5 over k in [0.95, 3 pi] within vertical bounds [-3.9, 5.1], shading allowed bands in blue and open spectral gaps m = 1, 2 in orange, with red circular markers indicating two pinned mixed-sign cluster states in gap m = 1 and one pinned state in gap m = 2 and clear annotations below the curve. Panel (b) plots the unclipped lowest matrix eigenvalue lambda_1(M_m) across gaps m = 1..6 at alpha = 4 for a zero-sum dipole (-2.0, +2.0) (blue line staying negative throughout) versus a positive-sum cluster (-3.5, +4.5) (orange dashed line crossing zero from negative to positive between m = 2 and m = 3).
-->

As Figure \ref{fig.intro_trapping} shows, whether bound states persist across high band gaps depends on the algebraic balance of the impurity strengths rather than the local depth of a single attractive site alone.

# Parity swapping and zero-sum dipole trapping {#sec.intro_dichotomy}

For two equal-strength defects separated by $d$ lattice spacings ($\beta_1 = \beta_2 = \beta$), $M_m$ has eigenvalues $\beta$ and $\beta + 2c_m/d$. Gap $m$ holds zero states for $\beta \ge 0$, one state for $0 < -\beta \le 2c_m/d$, and two states for $-\beta > 2c_m/d$. Under reflection across the pair midpoint, an eigenfunction either preserves its sign (even parity $+1$) or reverses its sign (odd parity $-1$). Conjugation by $(-1)^{mn}$ yields a clean parity rule: the lower state (when $\beta < 0$) has reflection parity $(-1)^{md}$, so when $d$ is odd its parity flips between even and odd across successive gaps.

Because $c_{m+1} > c_m$ grows strictly like $m^2\pi^2/\alpha$ and $L$ is positive semidefinite, $M_m$ increases monotonically across gaps and $N_m$ is nonincreasing in $m$. Whenever $\sum \beta_i < 0$, or $\sum \beta_i = 0$ with $\beta \neq 0$, $\lambda_1(M_m) < 0$ for every $c_m > 0$: an exact zero-sum dipole traps a state in every positive gap. For nonzero clusters ($\beta \neq 0$), only when $\sum \beta_i > 0$ do all bound states eventually escape across high positive gaps.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Sergio Albeverio, Friedrich Gesztesy, Raphael Høegh-Krohn, and Helge Holden, whose finite-impurity Kronig-Penney framework in *Solvable Models in Quantum Mechanics*, Second Edition, Chapter III.2.6, led us to the general finite-cluster negative-inertia classification and high-gap dichotomy on which the paper is built.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google), ChatGPT (OpenAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

Full proofs, Lean 4 formalization, C99 interval certification, and 50-digit cross-checks appear in *Signed finite-cluster inertia theorem for defect eigenvalues in every positive spectral gap of the one-dimensional Kronig-Penney comb* (https://github.com/mik-tf/kronig-penney-finite-cluster-signed-inertia-gaps).

# References {#sec.refs .unnumbered}

**[AGHH05]** S. Albeverio, F. Gesztesy, R. Høegh-Krohn, and H. Holden, *Solvable Models in Quantum Mechanics*, 2nd ed. (with an appendix by P. Exner), AMS Chelsea Publishing, Providence, RI, 2005, ISBN 978-0-8218-3624-8, doi:10.1090/chel/350.

**[Gla19]** M. L. Glasser, *A Note on the Exact Green Function for a Quantum System Decorated by Two or More Impurities*, Front. Phys. **7** (2019), 7, doi:10.3389/fphy.2019.00007.

**[GO10]** N. Goloschapova and L. Oridoroga, *On the negative spectrum of one-dimensional Schrödinger operators with point interactions*, Integral Equations Operator Theory **67** (2010), 1-14, doi:10.1007/s00020-010-1759-x, arXiv:0903.1180.

**[Kas72]** Z. A. Kasamanyan, *On the Theory of Impurity Levels*, Sov. Phys. JETP **34** (1972), 648-650.

**[RP95]** G. B. Rybicki and W. H. Press, *Class of fast methods for processing irregularly sampled or otherwise inhomogeneous one-dimensional data*, Phys. Rev. Lett. **74** (1995), 1060-1063, doi:10.1103/PhysRevLett.74.1060, arXiv:comp-gas/9405004.
