---
title: "Signed finite-cluster inertia theorem for defect eigenvalues in every positive spectral gap of the one-dimensional Kronig-Penney comb"
author: "Michaël Perreault"
description: "We prove that the number of discrete eigenvalues of a 1D repulsive Kronig-Penney comb with an arbitrary finite signed integer cluster of K delta defects in every positive spectral gap equals the negative inertia of diag(beta) + c_m L, classify equal-pair parity swapping, and establish a zero-sum dipole survival dichotomy."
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
header_title: "Signed inertia for Kronig-Penney defect clusters"
header-includes:
  - |
    ```{=latex}
    \usepackage{float}\floatplacement{figure}{H}
    \usepackage{needspace}
    \numberwithin{theorem}{section}\numberwithin{lemma}{section}
    \makeatletter\AtBeginDocument{\let\c@corollary\c@theorem\let\thecorollary\thetheorem}\makeatother
    ```
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** We establish an exact spectral-counting theorem for the one-dimensional repulsive Kronig-Penney Schrödinger operator $H_{\alpha,\beta} = -d^2/dx^2 + \alpha \sum_{n \in \mathbb{Z}} \delta(x-n) + \sum_{i=1}^K \beta_i \delta(x-n_i)$ ($\alpha > 0$) perturbed by any finite ordered integer cluster $\{n_1 < \dots < n_K\} \subset \mathbb{Z}$ of signed point interactions $\beta \in \mathbb{R}^K$. For every positive spectral gap $m \ge 1$, $(m^2\pi^2, (k_{\mathrm{high}}^{(m)})^2)$, exact sine-interpolation and $(-1)^{mn_i}$ conjugation map the secular condition to $(R(k)^{-1} + \mathrm{diag}(\beta))x = 0$, where $R(k)$ is a positive-definite Kac-Murdock-Szegő-type resolvent matrix whose inverse is explicitly tridiagonal and strictly decreasing in Loewner order across $(m\pi, k_{\mathrm{high}}^{(m)})$. Taking $k \to (k_{\mathrm{high}}^{(m)})^-$ yields $R(k)^{-1} \to c_m L$, where $c_m = (k_{\mathrm{high}}^{(m)})^2/\alpha + \alpha/4$ and $L$ is the weighted path Laplacian with conductances $1/(n_{i+1}-n_i)$. Thus every gap eigenvalue is simple and the open-gap count $N_m(\alpha,\beta)$ equals $n_-(\mathrm{diag}(\beta) + c_m L)$. For equal-strength defect pairs ($K=2$, $n_2 - n_1 = d$, $\beta_1 = \beta_2 = \beta$), the lower state (when present, $\beta < 0$) has physical reflection parity $(-1)^{md}$, swapping across successive gaps when $d$ is odd; for general clusters, $N_m \ge 1$ holds in every gap $m \ge 1$ when $\sum \beta_i < 0$ or $\sum \beta_i = 0$ with $\beta \neq 0$, whereas $\sum \beta_i > 0$ gives $N_m = 0$ above an explicit gap threshold. Seven finite-dimensional algebraic, limit, $K=2$ inertia, and survival propositions are formally proved in Lean 4 (`KPClusterInertia`, zero `sorry`), while continuum spectral-flow and parity steps are proved in prose, with sampled upper-edge inertias certified in zero-libm C99, secular roots polished in 50-digit `mpmath`, and selected equal-pair parities checked numerically.

**Keywords.** Kronig-Penney model, point interactions, spectral gaps, defect cluster, negative inertia, weighted path Laplacian, parity swapping, Lean 4.

**MSC 2020.** 34L40, 47E05, 81Q10, 15A18.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25837421](https://doi.org/10.5281/zenodo.25837421). Preprint. CC BY 4.0.*

# Introduction {#sec.intro}

Consider the one-dimensional periodic Kronig-Penney Hamiltonian with repulsive delta barriers of strength $\alpha > 0$ placed at every integer site, perturbed by an arbitrary finite ordered cluster $\{n_1 < n_2 < \dots < n_K\} \subset \mathbb{Z}$ ($K \ge 1$) of substitutional point defects with arbitrary real strengths $\beta = (\beta_1, \dots, \beta_K) \in \mathbb{R}^K$:
$$H_{\alpha, \beta} := -\frac{d^2}{dx^2} + \alpha \sum_{n \in \mathbb{Z}} \delta(x - n) + \sum_{i=1}^K \beta_i \delta(x - n_i) \qquad \text{on } L^2(\mathbb{R}).$$
Realized via the closed, lower-semibounded sesquilinear form on $H^1(\mathbb{R})$, $H_{\alpha, \beta}$ is a finite-rank singular perturbation of the periodic background operator $H_{\alpha, 0}$ [AGHH05]. Hence $\sigma_{\mathrm{ess}}(H_{\alpha, \beta}) = \sigma(H_{\alpha, 0})$ consists of absolutely continuous Bloch bands separated for $\alpha > 0$ by infinitely many open spectral gaps. At positive energies $E = k^2 > 0$, the $m$-th open spectral gap ($m \ge 1$) is $(m^2\pi^2, (k_{\mathrm{high}}^{(m)})^2)$, corresponding in wavevector to $k \in (m\pi, k_{\mathrm{high}}^{(m)})$, where $k_{\mathrm{high}}^{(m)} \in (m\pi, (m+1)\pi)$ is the unique solution of the upper band-edge equation $2\cos k + \alpha \sin k / k = 2(-1)^m$.

Single and paired impurities in the Kronig-Penney lattice have a substantial classical literature. Kasamanyan [Kas72] derived the single-site ($K = 1$) impurity Green's function equation and localized state. Albeverio, Gesztesy, Høegh-Krohn, and Holden [AGHH05, Ch. III.2.6, pp. 292-299] established the general $K$-impurity operator framework, proving the general upper bound of at most $K$ eigenvalues in each spectral gap and the precise substitutional sign classification for $K = 1$ (Theorem 2.6.4) as well as missing-site and interstitial limits. On the free line ($\alpha = 0$), Goloschapova and Oridoroga [GO10, Thm. 3.8, eq. (3.17)] proved the signed negative-spectrum count $n_-(\mathrm{diag}(\beta) + L)$ via boundary triplets (see also [AGHH05, Ch. II.2]). Dividing $M_m$ by $c_m > 0$ connects our periodic gap count to the free-line inertia at rescaled couplings $\beta / c_m$, whereas the substantive new step here is proving that $\mathrm{diag}(\beta) + c_m L$ counts the continuum defect eigenvalues in every positive spectral gap $m \ge 1$ of the periodic comb with the gap-dependent quadratic stiffness $c_m = (k_{\mathrm{high}}^{(m)})^2/\alpha + \alpha/4$. Glasser [Gla19] obtained the explicit $2 \times 2$ lattice Green's function determinant for two impurities, and related finite-defect and gap-counting questions for periodic Schrödinger operators appear in Gesztesy and Simon [GS93] and Kuchment [Kuc16]. However, in the inspected literature passages, we found no prior proof of the all-$K$, all-sign, all-gap negative-inertia count $N_m(\alpha, \beta) = n_-(\mathrm{diag}(\beta) + c_m L)$, the equal-pair physical parity-swapping law $(-1)^{md}$, or its periodic zero-sum dipole survival dichotomy.

A literature scan conducted on 30 December 2026 across arXiv, OpenAlex, Crossref, Zenodo, GitHub, Hexagon, and the static Lean Zulip archive through 25 October 2026, together with proof-body inspection of [AGHH05] (1988 edition plus Johannes F. Brasche's signed review Zbl 1078.81003 of Exner's 2005 appendix), [GO10], [Kas72], [Gla19], [Kuc16], and [RP95], and abstract/metadata inspection of [GS93], found no prior derivation of these periodic all-gap results.

Let $L \in \mathbb{R}^{K \times K}$ denote the symmetric weighted path Laplacian on $\{1, \dots, K\}$ with edge conductances $g_i := 1 / (n_{i+1} - n_i)$ for $i = 1, \dots, K - 1$, whose quadratic form is
$$x^T L x = \sum_{i=1}^{K-1} \frac{(x_{i+1} - x_i)^2}{n_{i+1} - n_i} \qquad (x \in \mathbb{R}^K),$$
with $L = (0)$ when $K = 1$. For any real symmetric matrix $M$, denote by $n_-(M)$ its negative inertia, namely the number of strictly negative eigenvalues of $M$ counted with multiplicity.

```{=latex}
\begin{theorem}[Exact signed finite-cluster inertia across all positive spectral gaps]\label{thm.inertia}
Let $\alpha > 0$, let $\{n_1 < n_2 < \dots < n_K\} \subset \mathbb{Z}$ ($K \ge 1$) be any finite ordered integer cluster, and let $\beta = (\beta_1, \dots, \beta_K) \in \mathbb{R}^K$ be arbitrary signed defect strengths. For every spectral gap $m \ge 1$, define the explicit gap stiffness constant
\[
c_m := \frac{k_{\mathrm{high}}^{(m)}}{|\sin(k_{\mathrm{high}}^{(m)})|} = \frac{(k_{\mathrm{high}}^{(m)})^2}{\alpha} + \frac{\alpha}{4} > 0,
\]
and set $M_m := \mathrm{diag}(\beta_1, \dots, \beta_K) + c_m L$. Then:
\begin{enumerate}[label=(\arabic*)]
\item Every eigenvalue of $H_{\alpha, \beta}$ in the $m$-th open spectral gap $(m^2\pi^2, (k_{\mathrm{high}}^{(m)})^2)$ is simple.
\item The exact number $N_m(\alpha, \beta)$ of discrete eigenvalues of $H_{\alpha, \beta}$ in the $m$-th open spectral gap equals the negative inertia of $M_m$:
\[
N_m(\alpha, \beta) = n_-\!\left(\mathrm{diag}(\beta_1, \dots, \beta_K) + c_m L\right).
\]
In particular, any zero eigenvalue of $M_m$ corresponds to a threshold state pinned at the upper band edge $k_{\mathrm{high}}^{(m)}$ and does not contribute to the open-gap count.
\end{enumerate}
\end{theorem}
```

<!-- statement
id: thm-inertia
label: PROVED
certificate: [results/verify.txt, results/c99_gcc15.txt]
-->

Theorem \ref{thm.inertia} compresses the transcendental continuum Sturm-Liouville spectral problem in gap $m$ into the negative inertia of a single explicit $K \times K$ symmetric tridiagonal matrix $M_m$. Because $c_m$ grows strictly and quadratically with $m$, comparing $M_m$ across gaps yields a complete classification for equal-strength defect pairs and a sharp asymptotic survival dichotomy for general mixed-sign clusters.

```{=latex}
\begin{theorem}[Exact equal-pair parity swapping and high-gap survival dichotomy]\label{thm.dichotomy}
Under the hypotheses of Theorem \ref{thm.inertia}:
\begin{enumerate}[label=(\arabic*)]
\item \textbf{Equal-strength defect pair ($K = 2$, $n_1 = 0$, $n_2 = d \ge 1$, $\beta_1 = \beta_2 = \beta$).} For every $m \ge 1$, the open gap $m$ contains $0$ eigenvalues if $\beta \ge 0$, exactly $1$ eigenvalue if $-\beta \in (0, 2 c_m / d]$, and $2$ eigenvalues if $-\beta > 2 c_m / d$. Moreover, under physical spatial reflection $x \mapsto d - x$ across the cluster midpoint, the lower gap eigenvalue (when present, i.e., $\beta < 0$) has reflection parity $\sigma_{\mathrm{phys}}^{(1)} = (-1)^{md}$, whereas the upper gap eigenvalue (when $-\beta > 2 c_m / d$) has opposite parity $\sigma_{\mathrm{phys}}^{(2)} = -(-1)^{md}$.
\item \textbf{Gap monotonicity and high-gap dichotomy.} For every fixed finite cluster $(\{n_i\}, \beta)$, $c_{m+1} > c_m \to +\infty$ as $m \to \infty$, so $N_{m+1}(\alpha, \beta) \le N_m(\alpha, \beta)$ for all $m \ge 1$. Furthermore:
\begin{itemize}
\item If $\sum_{i=1}^K \beta_i < 0$, or if $\sum_{i=1}^K \beta_i = 0$ with $\beta \neq 0$ (exact zero-sum multipole trapping), then $N_m(\alpha, \beta) \ge 1$ for every $m \ge 1$, and $N_m(\alpha, \beta) = 1$ for all sufficiently large $m$.
\item If $\sum_{i=1}^K \beta_i > 0$, then $N_m(\alpha, \beta) = 0$ for all $m$ satisfying
\[
m > \sqrt{\frac{\alpha}{\pi^2}\left(C_{\max}(\beta, \{n_i\}) - \frac{\alpha}{4}\right)_+},
\]
where
\[
C_{\max}(\beta, \{n_i\}) := \left(\frac{K \sum_{i=1}^K \beta_i^2}{\sum_{i=1}^K \beta_i} + \sum_{i=1}^K |\beta_i|\right)(n_K - n_1),
\]
with $N_m(\alpha, \beta) = 0$ for all $m \ge 1$ when $K = 1$ and $\beta_1 > 0$.
\end{itemize}
\end{enumerate}
\end{theorem}
```

<!-- statement
id: thm-dichotomy
label: PROVED
certificate: [results/verify.txt, results/c99_gcc15.txt]
-->

In particular, a repulsive defect paired with an equally strong attractive defect ($\beta_1 + \beta_2 = 0$, $\beta \neq 0$) traps exactly one bound state in every spectral gap $m \ge 1$ for all $\alpha > 0$, never escaping into the continuum bands even as the inter-band stiffness $c_m$ diverges. Conversely, even an arbitrarily deep local attractive impurity ($\min_i \beta_i \ll 0$) is eventually expelled from all high spectral gaps whenever the cluster total strength $\sum \beta_i$ is strictly positive.

The remainder of the paper is organized as follows. Section \ref{sec.resolvent} establishes the sine-interpolation reduction, the conjugated Kac-Murdock-Szegő resolvent $R(k)$, its exact tridiagonal inverse quadratic form, and the Loewner monotonicity that proves Theorem \ref{thm.inertia}. Section \ref{sec.dichotomy} proves Theorem \ref{thm.dichotomy}, including the explicit equal-pair parity-swap formula and the Rayleigh-quotient bounds for zero-sum and positive-sum clusters. Section \ref{sec.cert} summarizes the standalone Lean 4 library `KPClusterInertia`, the zero-libm fixed-point C99 interval certifier, and the 50-digit `mpmath` root-counting cross-checks.

# Sine-interpolation reduction and proof of Theorem 1.1 {#sec.resolvent}

## Band edges and the gap stiffness constant {#sec.band_edges}

On each open unit cell $(n, n + 1)$ ($n \in \mathbb{Z}$), any solution $u \in H^1(\mathbb{R})$ of $-u'' = k^2 u$ with $k \in (m\pi, (m+1)\pi)$ ($\sin k \neq 0$) is uniquely determined by its nodal values $u_n := u(n)$ through exact sine-interpolation:
$$u(x) = u_n \frac{\sin(k(n+1-x))}{\sin k} + u_{n+1} \frac{\sin(k(x-n))}{\sin k}, \qquad x \in [n, n+1].$$
Differentiating on $(n-1, n)$ and $(n, n+1)$ gives the one-sided derivatives $u'(n^+) = (-k\cos k \, u_n + k u_{n+1})/\sin k$ and $u'(n^-) = (-k u_{n-1} + k\cos k \, u_n)/\sin k$. Let $\tilde{\beta}_n := \beta_i$ if $n = n_i$ and $\tilde{\beta}_n := 0$ otherwise. Imposing the delta jump condition $u'(n^+) - u'(n^-) = (\alpha + \tilde{\beta}_n) u_n$ at every $n \in \mathbb{Z}$ and multiplying by $-\sin k / k$ yields the discrete tight-binding equation
$$-(u_{n+1} + u_{n-1}) + \Delta(k) u_n = -\tilde{\beta}_n \frac{\sin k}{k} u_n, \qquad \Delta(k) := 2\cos k + \alpha \frac{\sin k}{k}.$$
Because $\int_n^{n+1} |u(x)|^2 dx$ is uniformly equivalent to $|u_n|^2 + |u_{n+1}|^2$ for $k$ in any compact subset of $(m\pi, (m+1)\pi)$ (indeed $|\sin k| > 0$), $u \in L^2(\mathbb{R})$ holds if and only if $(u_n)_{n \in \mathbb{Z}} \in \ell^2(\mathbb{Z})$.

```{=latex}
\begin{lemma}[Uniqueness, monotonicity, and identity for $c_m$]\label{lem.cm}
For every $\alpha > 0$ and every integer $m \ge 1$, the equation $(-1)^m \Delta(k) = 2$ has a unique solution $k_{\mathrm{high}}^{(m)} \in (m\pi, (m+1)\pi)$, characterized by
\[
\tan\!\left(\frac{k_{\mathrm{high}}^{(m)} - m\pi}{2}\right) = \frac{\alpha}{2 k_{\mathrm{high}}^{(m)}}.
\]
Moreover, $(-1)^m \Delta(k) > 2$ for all $k \in (m\pi, k_{\mathrm{high}}^{(m)})$, $(-1)^m \Delta(k) < 2$ for $k \in (k_{\mathrm{high}}^{(m)}, (m+1)\pi)$, $k_{\mathrm{high}}^{(m+1)} - k_{\mathrm{high}}^{(m)} > \pi/2 > 0$, and
\[
c_m := \frac{k_{\mathrm{high}}^{(m)}}{|\sin(k_{\mathrm{high}}^{(m)})|} = \frac{(k_{\mathrm{high}}^{(m)})^2}{\alpha} + \frac{\alpha}{4},
\]
so that $c_{m+1} > c_m > m^2\pi^2/\alpha + \alpha/4$ for all $m \ge 1$.
\end{lemma}
```

<!-- statement
id: lem-cm
label: PROVED
certificate: [results/verify.txt, results/c99_gcc15.txt]
-->

*Proof of Lemma \ref{lem.cm}.*
Set $t := k - m\pi \in (0, \pi)$, so $(-1)^m \sin k = \sin t > 0$ and $(-1)^m \cos k = \cos t$. Thus $(-1)^m \Delta(k) = 2$ becomes $2(1 - \cos t) = \alpha \sin t / k$, i.e., $4\sin^2(t/2) = 2\alpha \sin(t/2)\cos(t/2)/k$. Dividing by $4\sin(t/2)\cos(t/2) > 0$ yields $\tan(t/2) = \alpha / (2(m\pi + t))$. On $t \in (0, \pi)$, the left-hand side increases strictly from $0$ to $+\infty$ while the right-hand side decreases strictly from $\alpha/(2m\pi) > 0$ to $\alpha/(2(m+1)\pi) > 0$, proving existence and uniqueness of $k_{\mathrm{high}}^{(m)}$ and the sign of $(-1)^m\Delta(k) - 2$ on each side. Since $k_{\mathrm{high}}^{(m)} \in (m\pi, (m+1)\pi)$, we immediately have $k_{\mathrm{high}}^{(m)} < (m+1)\pi < k_{\mathrm{high}}^{(m+1)}$. More sharply, define $F(k) := k - 2\arctan(\alpha/(2k))$ on $[\pi, \infty)$. Since $t_m = k_{\mathrm{high}}^{(m)} - m\pi \in (0, \pi)$ satisfies $t_m/2 = \arctan(\alpha/(2k_{\mathrm{high}}^{(m)}))$, we have $F(k_{\mathrm{high}}^{(m)}) = m\pi$ for every $m \ge 1$. Differentiating gives
$$F'(k) = 1 + \frac{4\alpha}{4k^2 + \alpha^2} \le 1 + \frac{1}{k} < 2 \qquad (k \ge \pi),$$
using $4\alpha k \le 4k^2 + \alpha^2$. Hence by the mean value theorem, $k_{\mathrm{high}}^{(m+1)} - k_{\mathrm{high}}^{(m)} = \pi / F'(\xi) > \pi/2$ for some $\xi \in (k_{\mathrm{high}}^{(m)}, k_{\mathrm{high}}^{(m+1)})$. Finally, setting $u := (-1)^m \sin k_{\mathrm{high}}^{(m)} = |\sin k_{\mathrm{high}}^{(m)}| > 0$ and $c := (-1)^m \cos k_{\mathrm{high}}^{(m)}$, the band-edge equation $2c + \alpha u / k_{\mathrm{high}}^{(m)} = 2$ gives $c = 1 - \alpha u / (2 k_{\mathrm{high}}^{(m)})$. Substituting into $c^2 + u^2 = 1$ yields $u(4(k_{\mathrm{high}}^{(m)})^2 + \alpha^2) = 4\alpha k_{\mathrm{high}}^{(m)}$, whence $k_{\mathrm{high}}^{(m)}/u = (k_{\mathrm{high}}^{(m)})^2/\alpha + \alpha/4$. Monotonicity $c_{m+1} > c_m$ follows immediately because $k \mapsto k^2/\alpha + \alpha/4$ is strictly increasing on $(0, \infty)$ and $k_{\mathrm{high}}^{(m)} > m\pi$. $\square$

## Conjugated Kac-Murdock-Szegő resolvent and exact tridiagonal inverse {#sec.inverse}

Inside the open gap $k \in (m\pi, k_{\mathrm{high}}^{(m)})$, we have $(-1)^m \Delta(k) > 2$ and $\sin k = (-1)^m |\sin k|$. Define $h = h(k) > 0$ uniquely by $2\cosh h(k) = (-1)^m \Delta(k)$, and conjugate the nodal sequence by $v_n := (-1)^{mn} u_n$. Because $(-1)^{m(n+1)} + (-1)^{m(n-1)} = 2(-1)^m (-1)^{mn}$, multiplying the discrete equation by $(-1)^{m(n+1)}$ transforms it to
$$(T_h v)_n := -(v_{n+1} + v_{n-1}) + 2\cosh h(k) \, v_n = -\tilde{\beta}_n \frac{|\sin k|}{k} v_n.$$
The discrete Helmholtz operator $T_h$ on $\ell^2(\mathbb{Z})$ is positive definite with spectrum $[2(\cosh h - 1), 2(\cosh h + 1)]$ and explicit Green's kernel $(T_h^{-1})_{n, j} = e^{-h|n-j|} / (2\sinh h)$. Setting $x_i := v_{n_i}$ for $i = 1, \dots, K$, any $\ell^2(\mathbb{Z})$ solution is uniquely determined by $x \in \mathbb{C}^K$ via $v_n = -(|\sin k|/k) \sum_{j=1}^K (T_h^{-1})_{n, n_j} \beta_j x_j$, and evaluating at $n = n_i$ reduces the eigenvalue problem $H_{\alpha,\beta} u = k^2 u$ on $k \in (m\pi, k_{\mathrm{high}}^{(m)})$ to the $K \times K$ secular system
$$\bigl(I_K + R(k)\,\mathrm{diag}(\beta)\bigr) x = 0, \qquad R_{ij}(k) := \frac{|\sin k|}{2k\sinh h(k)} e^{-h(k)|n_i - n_j|}.$$
Note that $R_{ij}(k) = (-1)^{m(n_i - n_j)} G_{\alpha, 0}(n_i, n_j; k^2)$, where $G_{\alpha, 0}(x, y; E)$ is the integral kernel of the unperturbed resolvent $(H_{\alpha, 0} - E)^{-1}$. The tridiagonal inverse of the non-uniform exponential matrix $(e^{-h|s_i - s_j|})$ is classical (see e.g. Rybicki and Press [RP95]); for completeness and to supply the explicit quadratic form needed for the path-Laplacian limit and our Lean 4 formalization, we record its inductive proof.

```{=latex}
\begin{lemma}[Exact tridiagonal inverse of the non-uniform exponential kernel]\label{lem.inverse}
Let $s_1 < s_2 < \dots < s_K$ be strictly increasing real sites, let $h > 0$, and define $E_h \in \mathbb{R}^{K \times K}$ by $(E_h)_{ij} := e^{-h|s_i - s_j|}$, with $\rho_i := e^{-h(s_{i+1} - s_i)} \in (0, 1)$ for $1 \le i \le K - 1$. Then $E_h$ is symmetric positive definite, its inverse $B_h := E_h^{-1}$ is symmetric and strictly tridiagonal ($(B_h)_{ij} = 0$ for $|i - j| > 1$) with strictly negative sub- and super-diagonal entries $(B_h)_{i, i+1} = -\rho_i / (1 - \rho_i^2) < 0$, and its quadratic form satisfies
\[
x^T B_h x = x_1^2 + \sum_{i=1}^{K-1} \frac{(x_{i+1} - \rho_i x_i)^2}{1 - \rho_i^2} \qquad \forall\, x \in \mathbb{R}^K.
\]
Furthermore, as $h \to 0^+$, $(2\sinh h)\, B_h \to L$, where $L$ is the weighted path Laplacian with conductances $g_i = 1 / (s_{i+1} - s_i)$.
\end{lemma}
```

<!-- statement
id: lem-inverse
label: PROVED
certificate: [results/verify.txt]
-->

*Proof of Lemma \ref{lem.inverse}.*
We proceed by induction on $K \ge 1$. For $K = 1$, $E_h = (1) = B_h$ and $x^T B_h x = x_1^2$. Suppose the result holds for $K$ sites $s_1 < \dots < s_K$ with inverse $B_h^{(K)}$, and append $s_{K+1} > s_K$ with $\rho_K := e^{-h(s_{K+1} - s_K)} \in (0, 1)$ and $w_K := 1 / (1 - \rho_K^2)$. Since $s_i \le s_K < s_{K+1}$ for all $1 \le i \le K$, we have $|s_{K+1} - s_i| = (s_{K+1} - s_K) + (s_K - s_i)$, so the $(K+1)$-st column of $E_h^{(K+1)}$ is $(\rho_K v^T, 1)^T$, where $v = E_h^{(K)} e_K$ is the $K$-th column of $E_h^{(K)}$. Define $B_h^{(K+1)}$ by the rank-1 Schur update
$$B_h^{(K+1)} := \begin{pmatrix} B_h^{(K)} + \rho_K^2 w_K e_K e_K^T & -\rho_K w_K e_K \\ -\rho_K w_K e_K^T & w_K \end{pmatrix}.$$
Because $B_h^{(K)} v = e_K$ and $e_K^T v = (E_h^{(K)})_{KK} = 1$, block multiplication with $w_K(1 - \rho_K^2) = 1$ gives
\begin{align*}
(B_h^{(K+1)} E_h^{(K+1)})_{11} &= B_h^{(K)} E_h^{(K)} + \rho_K^2 w_K e_K (e_K^T E_h^{(K)} - v^T) = I_K, \\
(B_h^{(K+1)} E_h^{(K+1)})_{12} &= \rho_K B_h^{(K)} v + \rho_K(\rho_K^2 - 1) w_K e_K = \rho_K e_K - \rho_K e_K = 0, \\
(B_h^{(K+1)} E_h^{(K+1)})_{21} &= \rho_K w_K (v^T - e_K^T E_h^{(K)}) = 0, \\
(B_h^{(K+1)} E_h^{(K+1)})_{22} &= w_K(1 - \rho_K^2) = 1,
\end{align*}
so $B_h^{(K+1)} E_h^{(K+1)} = I_{K+1}$. Since $B_h^{(K)}$ is symmetric tridiagonal, adding $\rho_K^2 w_K$ to the $(K,K)$ entry and attaching $-\rho_K w_K$ at $(K, K+1)$ and $(K+1, K)$ preserves symmetry and strict tridiagonality. Moreover, for $x = (x', x_{K+1}) \in \mathbb{R}^{K+1}$,
\begin{align*}
x^T B_h^{(K+1)} x &= (x')^T B_h^{(K)} x' + w_K \bigl(\rho_K^2 x_K^2 - 2\rho_K x_K x_{K+1} + x_{K+1}^2\bigr) \\
&= (x')^T B_h^{(K)} x' + \frac{(x_{K+1} - \rho_K x_K)^2}{1 - \rho_K^2}.
\end{align*}
This quadratic form is strictly positive for every $x \neq 0$, so $B_h$ and $E_h = B_h^{-1}$ are positive definite. Finally, multiplying by $2\sinh h$ and letting $h \to 0^+$, we have $2\sinh h \to 0$, $\rho_i = e^{-h(s_{i+1}-s_i)} \to 1$, and $(2\sinh h)/(1 - e^{-2h(s_{i+1}-s_i)}) \to 1/(s_{i+1} - s_i)$, yielding $(2\sinh h)\,x^T B_h x \to \sum_{i=1}^{K-1} (x_{i+1}-x_i)^2/(s_{i+1}-s_i) = x^T L x$ for every $x \in \mathbb{R}^K$, and hence $(2\sinh h)\,B_h \to L$ entrywise by polarization of symmetric bilinear forms. $\square$

## Loewner monotonicity and proof of Theorem 1.1 {#sec.proof1}

By Lemma \ref{lem.inverse}, $R(k) = (|\sin k| / (2k\sinh h(k))) E_{h(k)}$ is positive definite for all $k \in (m\pi, k_{\mathrm{high}}^{(m)})$, so $(I_K + R(k)\mathrm{diag}(\beta))x = 0$ is equivalent to $A(k) x = 0$, where
$$A(k) := R(k)^{-1} + \mathrm{diag}(\beta) = \frac{2k\sinh h(k)}{|\sin k|} B_{h(k)} + \mathrm{diag}(\beta).$$
Let $\mu_1(k) \le \dots \le \mu_K(k)$ denote the ordered real eigenvalues of the real symmetric matrix $A(k)$.

*Proof of Theorem \ref{thm.inertia}.*
For every $k \in (m\pi, k_{\mathrm{high}}^{(m)})$, Lemma \ref{lem.inverse} implies that $R(k)^{-1}$ and hence $A(k)$ is real symmetric and irreducible tridiagonal with strictly negative off-diagonal entries $A_{i, i+1}(k) < 0$. Every irreducible real symmetric tridiagonal matrix has pairwise distinct eigenvalues $\mu_1(k) < \mu_2(k) < \dots < \mu_K(k)$ and nullity $\dim \ker A(k) \le 1$. Because $x \mapsto u$ defined by sine-interpolation of $u_n = (-1)^{mn} v_n$ is a linear isomorphism between $\ker A(k)$ and $\ker(H_{\alpha,\beta} - k^2) \subset \mathrm{Dom}(H_{\alpha,\beta})$, every eigenvalue of $H_{\alpha,\beta}$ in $(m^2\pi^2, (k_{\mathrm{high}}^{(m)})^2)$ is simple, proving (1).

To prove (2), recall that $R(k) = D_m G(k^2) D_m$, where $D_m = \mathrm{diag}((-1)^{mn_1}, \dots, (-1)^{mn_K})$ and $G_{ij}(E) = G_{\alpha, 0}(n_i, n_j; E)$. On the gap $E \in (m^2\pi^2, (k_{\mathrm{high}}^{(m)})^2)$ outside $\sigma(H_{\alpha, 0})$, the map $E \mapsto (H_{\alpha, 0} - E)^{-1} : H^{-1}(\mathbb{R}) \to H^1(\mathbb{R})$ is real-analytic with derivative $(H_{\alpha, 0} - E)^{-2}$. For any nonzero $x \in \mathbb{R}^K$, the function $\psi_E(y) := \sum_{j=1}^K (D_m x)_j G_{\alpha, 0}(y, n_j; E)$ lies in $H^1(\mathbb{R}) \subset L^2(\mathbb{R})$ and is nonzero because its derivative jump minus $\alpha \psi_E$ at $n_j$ equals $-(D_m x)_j$. Consequently,
$$\frac{d}{dE} \langle x, R(k) x \rangle = \int_{\mathbb{R}} |\psi_E(y)|^2 \, dy > 0.$$
Since $E = k^2$ is strictly increasing in $k$, $R'(k) \succ 0$ in Loewner order, whence $\frac{d}{dk} A(k) = \frac{d}{dk}(R(k)^{-1}) = -R(k)^{-1} R'(k) R(k)^{-1} \prec 0$. Because each $\mu_j(k)$ is simple for every $k \in (m\pi, k_{\mathrm{high}}^{(m)})$, each branch $k \mapsto \mu_j(k)$ is real-analytic and satisfies $\mu_j'(k) = \langle \phi_j(k), A'(k)\phi_j(k) \rangle < 0$ by the Hellmann-Feynman formula for normalized eigenvectors $\phi_j(k)$.

At the lower gap edge $k = m\pi + \varepsilon$ ($\varepsilon \to 0^+$), Taylor expansion gives $2\cosh h = 2 + (\alpha/(m\pi))\varepsilon + O(\varepsilon^2)$, so $h \sim \sqrt{\alpha \varepsilon/(m\pi)}$ and $|\sin k|/(2k\sinh h) \sim \sqrt{\varepsilon}/(2\sqrt{\alpha m\pi}) \to 0^+$. Because $E_h$ has entries bounded by $1$, $\|R(k)\| \to 0$ and $\lim_{k \to m\pi^+} \mu_j(k) = +\infty$ for all $1 \le j \le K$. At the upper gap edge $k \to (k_{\mathrm{high}}^{(m)})^-$, we have $h(k) \to 0^+$ and $k/|\sin k| \to c_m$ by Lemma \ref{lem.cm}; therefore Lemma \ref{lem.inverse} gives
$$\lim_{k \to (k_{\mathrm{high}}^{(m)})^-} A(k) = c_m L + \mathrm{diag}(\beta) = M_m,$$
so $\lim_{k \to (k_{\mathrm{high}}^{(m)})^-} \mu_j(k) = \lambda_j(M_m)$, the $j$-th ordered eigenvalue of $M_m$. By strict decrease of each continuous branch $\mu_j(k)$ from $+\infty$ to $\lambda_j(M_m)$, $\mu_j(k)$ vanishes in $(m\pi, k_{\mathrm{high}}^{(m)})$ (at a unique point) if and only if $\lambda_j(M_m) < 0$. If $\lambda_j(M_m) = 0$, then $\mu_j(k) > 0$ throughout the open interval $(m\pi, k_{\mathrm{high}}^{(m)})$, so zero eigenvalues of $M_m$ do not contribute to the open-gap count.

Moreover, at the upper band edge $k = k_{\mathrm{high}}^{(m)}$, Lemma \ref{lem.cm} gives $(-1)^m \Delta(k_{\mathrm{high}}^{(m)}) = 2$ and $\sin k_{\mathrm{high}}^{(m)} / k_{\mathrm{high}}^{(m)} = (-1)^m / c_m$, so the conjugated nodal recurrence becomes $-(v_{n+1} + v_{n-1}) + 2 v_n = -\tilde{\beta}_n c_m^{-1} v_n$. Outside $[n_1, n_K]$ where $\tilde{\beta}_n = 0$, $v_{n+1} - 2v_n + v_{n-1} = 0$ is affine, hence bounded as $n \to \pm\infty$ if and only if $v_n = v_{n_1}$ for all $n \le n_1$ and $v_n = v_{n_K}$ for all $n \ge n_K$; similarly, on each defect-free block $[n_i, n_{i+1}]$, $v_n$ is affine with constant increment $(x_{i+1} - x_i)/(n_{i+1} - n_i)$ where $x_i := v_{n_i}$. Imposing the recurrence at $n = n_i$ ($1 \le i \le K$) is therefore equivalent to $(Lx)_i = -c_m^{-1}\beta_i x_i$, i.e., $M_m x = 0$. If $x \neq 0$, then at least one of $x_1$ or $x_K$ must be nonzero (if $x_1 = 0$, then $v_n = 0$ on $n \le n_1$ forces $v_n = 0$ everywhere by the forward recurrence, contradicting $x \neq 0$), so sine-interpolation of $u_n = (-1)^{mn} v_n$ yields a bounded non-$L^2$ threshold state $u \in L^\infty(\mathbb{R}) \cap H^1_{\mathrm{loc}}(\mathbb{R}) \setminus L^2(\mathbb{R})$ solving $-u'' + (\alpha\sum_{n\in\mathbb{Z}}\delta(x-n) + \sum_{i=1}^K \beta_i \delta(x-n_i))u = (k_{\mathrm{high}}^{(m)})^2 u$ distributionally (outside $\mathrm{Dom}(H_{\alpha,\beta}) \subset L^2(\mathbb{R})$) if and only if $0 \in \sigma(M_m)$. Since $\mu_1(k) < \dots < \mu_K(k)$, distinct branches produce distinct open-gap zeros, and thus $N_m(\alpha, \beta) = \#\{j : \lambda_j(M_m) < 0\} = n_-(M_m)$. $\square$

Figure \ref{fig.resolvent} illustrates Theorem \ref{thm.inertia} for the four-site mixed-sign cluster $\{0, 1, 4, 6\}$ with $\alpha = 3.5$ and $\beta = (-3.0, +2.0, -4.5, -1.0)$: in gap $m = 1$, two eigenvalue branches $\mu_1(k), \mu_2(k)$ descend below zero to $\lambda_1(M_1), \lambda_2(M_1) < 0$, while in higher gaps $m \ge 2$ the growth of $c_m$ pushes $\lambda_2(M_m)$ positive so that $N_1 = 2$ drops to $N_2 = N_3 = N_4 = 1$.

![Secular eigenvalue flow and across-gap climb for the mixed-sign cluster $\{0, 1, 4, 6\}$ ($\alpha = 3.5$, $\beta = (-3.0, +2.0, -4.5, -1.0)$). Panel (a) plots all four unclipped ordered eigenvalues $\mu_j(k)$ of $R(k)^{-1} + \mathrm{diag}(\beta)$ inside gap $m = 1$, descending strictly to $\lambda_j(M_1)$ at $k_{\mathrm{high}}^{(1)}$ (squares) and crossing zero at the two exact gap states $k_1, k_2$ (open circles), with a magnified inset isolating $k_2$ from $k_{\mathrm{high}}^{(1)}$. Panel (b) shows the monotone increase of all four eigenvalues $\lambda_j(M_m)$ across $m = 1 \dots 4$, reducing $N_1 = 2$ to $N_2 = N_3 = N_4 = 1$.](figures/fig1_resolvent_monotonicity.pdf){#fig.resolvent}

<!-- audio-description
Two-panel line figure. Panel (a) plots all four unclipped ordered secular matrix eigenvalues mu_1(k) through mu_4(k) over the sampled interior interval [pi + 0.08, k_high^(1) - 10^-6] of the first spectral gap (m = 1, theoretical gap (pi, k_high^(1)) with k_high^(1) near 3.97, where branches diverge toward +infinity as k -> pi^+), for alpha = 3.5 and cluster sites {0, 1, 4, 6} with strengths (-3.0, 2.0, -4.5, -1.0). All four curves decrease monotonically to square markers at k_high^(1), with mu_1(k) and mu_2(k) crossing zero at open circular markers near k = 3.803 and k = 3.965 while mu_3(k) and mu_4(k) remain strictly positive below an upper-right legend. A magnified inset over k in [3.94, k_high^(1) + 0.008] and [-1.2, 1.2] cleanly separates the second zero k_2 from k_high^(1). Panel (b) plots all four unclipped eigenvalues lambda_1(M_m) through lambda_4(M_m) up to 115 against gap index m = 1, 2, 3, 4 with a centered persistence callout arrow above the negative branch: lambda_1 remains negative across all four gaps, whereas lambda_2 starts negative at m = 1 and rises above zero by m = 2, reducing N_m from 2 to 1.
-->

The monotone spectral-flow picture in Figure \ref{fig.resolvent} shows why the open-gap eigenvalue count is completely governed by the upper-edge matrix $M_m$, setting the stage for the two-site parity analysis and high-gap survival dichotomy.

# Two-site parity swapping and high-gap dichotomy {#sec.dichotomy}

We now prove Theorem \ref{thm.dichotomy}, extracting both the exact $K = 2$ threshold and parity-swapping structure and the general $K$-site survival dichotomy.

## Equal defect pair and parity swapping {#sec.k2}

For $K = 2$ with sites $n_1 = 0$, $n_2 = d \ge 1$, and equal strengths $\beta_1 = \beta_2 = \beta$, the weighted path Laplacian is $L = \frac{1}{d}\begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$, so
$$M_m = \begin{pmatrix} \beta + c_m / d & -c_m / d \\ -c_m / d & \beta + c_m / d \end{pmatrix}.$$
Its quadratic form on $x \in \mathbb{R}^2$ diagonalizes in the symmetric and antisymmetric coordinates $x_1 \pm x_2$:
$$x^T M_m x = \beta \frac{(x_1 + x_2)^2}{2} + \left(\beta + \frac{2c_m}{d}\right)\frac{(x_1 - x_2)^2}{2}.$$
Hence the eigenvalues of $M_m$ are $\lambda_1(M_m) = \beta$ (eigenvector $(1, 1)^T$) and $\lambda_2(M_m) = \beta + 2c_m/d$ (eigenvector $(1, -1)^T$). By Theorem \ref{thm.inertia}, $N_m = 0$ if $\beta \ge 0$, $N_m = 1$ if $-2c_m/d \le \beta < 0$ (including the boundary $\beta = -2c_m/d$, where $\lambda_2 = 0$ gives no open-gap mode), and $N_m = 2$ if $\beta < -2c_m/d$.

To determine the physical spatial parity, observe that because $d \in \mathbb{Z}$, the comb potential $\alpha \sum_{n\in\mathbb{Z}} \delta(x - n)$ and the equal pair $\beta(\delta(x) + \delta(x-d))$ are both invariant under reflection $P_d : u(x) \mapsto u(d - x)$ across the midpoint $x = d/2$. Since every gap eigenvalue is simple by Theorem \ref{thm.inertia}(1), each gap eigenfunction $u$ satisfies $u(d - x) = \sigma_{\mathrm{phys}} u(x)$ for a unique $\sigma_{\mathrm{phys}} \in \{+1, -1\}$, so $u(d) = \sigma_{\mathrm{phys}} u(0)$. Meanwhile, in conjugated coordinates $v_n = (-1)^{mn} u(n)$, the secular matrix $A(k) = R(k)^{-1} + \beta I_2$ has identical diagonal entries $a(k) + \beta$ and negative off-diagonal entries $-b(k) < 0$. Its two ordered eigenvalue branches are $\mu_1(k) = a(k) - b(k) + \beta$ with eigenvector $x = (1, 1)^T$ and $\mu_2(k) = a(k) + b(k) + \beta$ with eigenvector $x = (1, -1)^T$. Therefore, the lower root $k_1$ ($\mu_1(k_1) = 0$) satisfies $v_d / v_0 = +1$, while the upper root $k_2 > k_1$ ($\mu_2(k_2) = 0$, present when $-\beta > 2c_m/d$) satisfies $v_d / v_0 = -1$. Inverting the conjugation $u(d) / u(0) = (-1)^{md} (v_d / v_0)$ yields
$$\sigma_{\mathrm{phys}}^{(1)} = (-1)^{md}, \qquad \sigma_{\mathrm{phys}}^{(2)} = -(-1)^{md}.$$
Thus the physical parities of the lower and upper gap states swap whenever $md$ changes parity, which extends the classical two-impurity determinant formula [Gla19] with an exact gap-by-gap inertia and parity law.

## General cluster monotonicity and high-gap survival {#sec.survival}

*Proof of Theorem \ref{thm.dichotomy}.*
Part (1) is proved in Section \ref{sec.k2}. For part (2), Lemma \ref{lem.cm} gives $c_{m+1} > c_m > 0$. Since $L$ is positive semidefinite, $M_{m+1} = M_m + (c_{m+1} - c_m) L \succeq M_m$ in Loewner order, so $\lambda_j(M_{m+1}) \ge \lambda_j(M_m)$ for all $1 \le j \le K$ by Courant-Fischer min-max characterization, whence $N_{m+1}(\alpha, \beta) \le N_m(\alpha, \beta)$.

Assume first that $S := \sum_{i=1}^K \beta_i < 0$. Testing $M_m$ on the constant vector $\mathbf{1} = (1, \dots, 1)^T \in \ker L$ yields $\mathbf{1}^T M_m \mathbf{1} = S < 0$, so $\lambda_1(M_m) < 0$ and $N_m \ge 1$ for every $m \ge 1$. Next, set $B_2 := \sum_{i=1}^K \beta_i^2$. If $S = 0$ with $\beta \neq 0$ (so $K \ge 2$ and $B_2 > 0$), set $Q_m := \sum_{i=1}^K \beta_i^3 + c_m \beta^T L \beta$, $D_m := \max(1, Q_m) > 0$, and $\varepsilon_m := B_2 / D_m > 0$. Testing $M_m$ against $x := \mathbf{1} - \varepsilon_m \beta$ gives
$$x^T M_m x = \sum_{i=1}^K \beta_i - 2\varepsilon_m B_2 + \varepsilon_m^2 Q_m = -2\varepsilon_m B_2 + \varepsilon_m^2 Q_m \le -\varepsilon_m B_2 < 0,$$
since $\sum \beta_i = 0$ and $\varepsilon_m Q_m \le \varepsilon_m D_m = B_2$. Hence $N_m \ge 1$ for every $m \ge 1$ and every $c_m > 0$. Moreover, for $K \ge 2$ and $S \le 0$ (with $\beta \neq 0$ when $S = 0$), the restriction of $L$ to $\mathbf{1}^\perp$ is strictly positive definite with Fiedler eigenvalue $\lambda_2(L) > 0$. By Cauchy interlacing, once $c_m \lambda_2(L) + \min_i \beta_i > 0$, the $(K-1)\times(K-1)$ compression of $M_m$ to $\mathbf{1}^\perp$ is positive definite, so $\lambda_2(M_m) > 0$ and $N_m = 1$ for all sufficiently large $m$.

Finally, suppose $S > 0$. If $K = 1$, $M_m = (\beta_1) \succ 0$ gives $N_m = 0$ for all $m \ge 1$. For $K \ge 2$, let $x \in \mathbb{R}^K \setminus \{0\}$, set $\mu := \frac{1}{K} \sum_{i=1}^K x_i$ and $y_i := x_i - \mu$, and write $D := n_K - n_1$. By telescoping and Cauchy-Schwarz along the weighted path, $(x_i - x_j)^2 \le |n_i - n_j| (x^T L x) \le D (x^T L x)$ for all $i, j$, whence $y_i^2 = (\frac{1}{K}\sum_j (x_i - x_j))^2 \le D(x^T L x)$ and $\sum_{i=1}^K y_i^2 \le K D (x^T L x)$. If $x^T L x = 0$, then $y = 0$, $x = \mu \mathbf{1}$ ($\mu \neq 0$), and $x^T M_m x = S \mu^2 > 0$. If $x^T L x > 0$, expanding $x_i = \mu + y_i$ and applying $S\mu^2 + 2\mu \sum_i \beta_i y_i \ge -(\sum_i \beta_i y_i)^2 / S$ yields
$$x^T M_m x \ge -\frac{B_2 \sum_{i=1}^K y_i^2}{S} - \sum_{i=1}^K |\beta_i| y_i^2 + c_m (x^T L x) \ge (c_m - C_{\max})(x^T L x),$$
where $C_{\max} := (K B_2 / S + \sum_{i=1}^K |\beta_i|)(n_K - n_1)$. Whenever $m > \sqrt{\frac{\alpha}{\pi^2}(C_{\max} - \alpha/4)_+}$, we have $m^2\pi^2/\alpha > (C_{\max} - \alpha/4)_+ \ge C_{\max} - \alpha/4$, so Lemma \ref{lem.cm} gives $c_m > m^2\pi^2/\alpha + \alpha/4 > C_{\max}$, ensuring that $M_m$ is strictly positive definite and $N_m = 0$. $\square$

Figure \ref{fig.dichotomy} compares the $K = 2$ threshold curves and parity-swap regimes against the three-way high-gap survival dichotomy across spectral gaps $m = 1 \dots 6$.

![Two-site inertia thresholds and high-gap survival dichotomy. Panel (a) displays the exact threshold curves $-\beta = 2c_m / d$ for $d = 1$ (solid blue circles, shaded $N_m=1$ and $N_m=2$ regimes whose physical reflection parities swap across odd/even $m$ since $md=m$) and $d = 2$ (dashed purple squares) at $\alpha = 4$. Panel (b) compares gap counts $N_m$ across $m = 1 \dots 6$ (vertically offset by $+0.05$ for negative-sum and $-0.05$ for positive-sum throughout) for negative-sum ($\alpha = 3.5$, $K = 4$, stabilizes at $1$), zero-sum multipole ($\alpha = 3.0$, $K = 4$, $N_m = 1$ throughout), and positive-sum ($\alpha = 2.0$, $K = 3$, drops from $N_3 = 1$ to $N_4 = 0$).](figures/fig2_k2_parity_and_dichotomy.pdf){#fig.dichotomy}

<!-- audio-description
Two-panel phase and count diagram. Panel (a) plots attractive coupling depth minus beta versus gap index m = 1, 2, 3, 4 at alpha = 4, showing two increasing threshold curves 2*c_m/d for d = 1 (solid blue circles) and d = 2 (dashed purple squares). Shaded regions below and above the d = 1 curve indicate N_m = 1 and N_m = 2 regimes whose physical reflection parities (-1)^m and -(-1)^m swap between odd and even gaps m. Panel (b) displays step trajectories of the gap eigenvalue count N_m across m = 1..6 (with constant vertical offsets +0.05 for negative-sum and -0.05 for positive-sum across all six gaps, including isolated steps, for legibility) for three clusters: a negative-sum K = 4 cluster dropping from 2 to 1, a zero-sum K = 4 multipole cluster holding N_m = 1 across all six gaps, and a positive-sum K = 3 cluster dropping from N_3 = 1 to N_4 = 0 at m = 4.
-->

These computed trajectories confirm the monotonicity and asymptotic dichotomy proved in Theorem \ref{thm.dichotomy}, with zero-sum and negative-sum clusters retaining a single gap state at large $m$ while positive-sum clusters become empty once $c_m > C_{\max}$.

# Formal verification and numerical certification {#sec.cert}

The seven finite-dimensional algebraic, quadratic-form limit, $K=2$ inertia, and survival/cutoff propositions in Theorems \ref{thm.inertia} and \ref{thm.dichotomy} are verified in Lean 4 and cross-checked on sampled clusters by a zero-libm fixed-point C99 interval certifier and 50-digit symbolic-numerical computations in Python.

| Case | $(\alpha, m)$ | Sites $\{n_i\}$ | Strengths $\beta$ | $c_m$ | $N_m$ | Roots $k_*$ |
|---|---|---|---|---:|---:|---|
| Pair a | $(4.0, 1)$ | $\{0,2\}$ | $(-5.1,-5.1)$ | $5.1159$ | $1$ | $3.7360$ |
| Pair b | $(4.0, 1)$ | $\{0,2\}$ | $(-5.2,-5.2)$ | $5.1159$ | $2$ | $3.7272, 4.0573$ |
| Quad a | $(3.5, 1)$ | $\{0,1,4,6\}$ | $(-3,2,-4.5,-1)$ | $5.3819$ | $2$ | $3.8029, 3.9655$ |
| Quad b | $(3.5, 2)$ | $\{0,1,4,6\}$ | $(-3,2,-4.5,-1)$ | $14.0392$ | $1$ | $6.7297$ |
| Quint a | $(2.0, 1)$ | $\{0,2,5,9,10\}$ | $(-1.5,-10,5,-8,1)$ | $7.2462$ | $2$ | $3.3255, 3.4319$ |
| Quint b | $(2.0, 3)$ | $\{0,2,5,9,10\}$ | $(-1.5,-10,5,-8,1)$ | $46.8847$ | $1$ | $9.5804$ |
| Dipole | $(4.0, 1)$ | $\{0,1\}$ | $(-0.5,0.5)$ | $5.1159$ | $1$ | $4.0575$ |
| Multipole | $(3.0, 3)$ | $\{0,2,5,6\}$ | $(2,-3,4,-3)$ | $32.3120$ | $1$ | $9.7304$ |
| Escape a | $(2.0, 3)$ | $\{0,1,3\}$ | $(-10,11,1)$ | $46.8847$ | $1$ | $9.6315$ |
| Escape b | $(2.0, 4)$ | $\{0,1,3\}$ | $(-10,11,1)$ | $81.4404$ | $0$ | none |

: Certified upper-edge negative-inertia counts $N_m = n_-(M_m)$ (C99 `Q96.96` / Sturm) and 50-digit `mpmath` secular roots $\det(R(k)^{-1} + \mathrm{diag}(\beta)) = 0$ across mixed-sign, zero-sum, and positive-sum clusters (full 10-digit values appear in `results/verify.txt`).

In Lean 4 (`v4.36.0` with Mathlib), the standalone proved library `KPClusterInertia` (`lean/KPClusterInertia/*.lean`, verified via `lake build`, `AxiomsCheck.lean`, and per-module `leanchecker`) contains zero `sorry`, zero `native_decide`, and only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), while `lean/Challenge.lean` is the compact 96-line statement-only audit template whose seven signatures match `KPClusterInertia` via `lean-challenge-check`:

- `exp_kernel_tridiagonal_inverse` (both inverse products, tridiagonal zeros, and quadratic form) and `gap_stiffness_identity` (conditional algebraic identity);
- `limit_weighted_path_laplacian` (right limit of the quadratic form for each fixed vector) and `k2_exact_inertia_classification` (four-regime quadratic-form inertia classification);
- `negative_sum_survival` and `zero_sum_survival_theorem` (existence of a negative quadratic-form witness);
- `positive_sum_high_gap_vanishing` (existence of an upper cutoff $C$ in $c$).

The standalone zero-libm C99 certifier (`code/certify_kp_inertia.c`) implements 192-bit `Q96.96` fixed-point interval arithmetic (resolution $2^{-96}$), Machin's $\pi$ enclosure, range-reduced alternating Taylor enclosures for $\sin$ and $\cos$, 75-step monotone bisection for $k_{\mathrm{high}}^{(m)}$, outward-rounded 16-digit decimal bounds for $c_m$, and Sylvester-Sturm principal-minor sign counting with explicit boundary handling on the sampled upper-edge matrices $M_m$. Across GCC 15.2.0 and GCC 13.3.0 with strict C99 flags (`-std=c99`, `-Wall`, `-Wextra`, `-Werror`, `-pedantic`, `-ffp-contract=off`, `-mno-fma`, `-fno-builtin`), object inspection confirms zero FMA instructions and zero `libm` dependencies; `-O0`, `-O2`, and `-fsanitize=undefined -fno-sanitize-recover=all` binaries produce byte-identical output (`sha256` in `results/c99_gcc15.txt`, independently confirmed with `-fsanitize=undefined,address` outside memory-capped sandboxes), pass all 12 clusters (including strong-barrier $\alpha = 10$ and zero-sum dipole $m = 4$), the three $\alpha = 4, d = 2, m = 1$ boundary checks, the strong-barrier $\alpha = 3\pi$ $\pi/2$-overlap and $\alpha \in \{3\pi, 10\}$ spacing checks (`strong_barrier_spacing`), and the decimal-printer regressions (`-0.5` and $\pm(2^{64}-2^{-96})$), and reject all three sabotage mutants.

Independently, `code/verify.py` builds the conjugated tridiagonal matrix $R(k)^{-1} + \mathrm{diag}(\beta)$, checks the exact symbolic $K = 4$ inverse, the $h \to 0^+$ limit, and the $c_m$ identity in SymPy, tests ordered eigenvalue monotonicity across a 250-point grid in gaps $m = 1 \dots 4$, polishes all secular roots to $|\det A| < 10^{-40}$ at 50-digit working precision in `mpmath` across 15 main cases (including $\alpha = 3\pi$ and $\alpha = 10$ gap width and spacing assertions), checks five equal-pair physical parity configurations $\sigma_{\mathrm{phys}}^{(1)} = (-1)^{md}$, and checks the $k_{\mathrm{high}}^{(1)} - 10^{-12}$ near-threshold count for $\alpha = 4, d = 2, m = 1$.

# Concluding remarks {#sec.concluding}

We have established an exact negative-inertia classification for defect eigenvalues in every positive spectral gap $m \ge 1$ of the one-dimensional repulsive Kronig-Penney comb perturbed by an arbitrary finite ordered integer cluster of signed delta defects, together with an explicit equal-pair physical parity-swapping law and a complete high-gap survival dichotomy distinguishing $\sum \beta_i \le 0$ ($\beta \neq 0$) trapping from $\sum \beta_i > 0$ high-gap emptiness. The zero cluster $\beta = 0$ has $N_m = 0$ for every $m \ge 1$.

Three scope boundaries apply to these results. First, all theorems assume strictly repulsive background comb coupling $\alpha > 0$ and strictly distinct integer defect positions $n_1 < \dots < n_K$. Second, the classification covers every positive spectral gap $m \ge 1$ ($E \in (m^2\pi^2, (k_{\mathrm{high}}^{(m)})^2)$) and excludes the semi-infinite bottom gap below the lowest Bloch band edge; moreover, the reflection parity classification in Theorem \ref{thm.dichotomy}(1) applies specifically to equal-strength pairs ($\beta_1 = \beta_2 = \beta$). Third, the Lean 4 formalization (`KPClusterInertia`) covers the seven finite-dimensional algebraic, quadratic-form limit, $K = 2$ inertia, and survival/cutoff propositions listed in Section \ref{sec.cert}, while Lemma \ref{lem.cm}'s existence/spacing, matrix polarization, continuum resolvent analyticity, Hellmann-Feynman branch flow, upper-edge threshold states, $K = 2$ reflection parity, cross-gap Loewner monotonicity, eventual $N_m = 1$ uniqueness, and explicit $m$-index cutoff are proved in prose in Sections \ref{sec.resolvent} and \ref{sec.dichotomy}, with sampled edge inertias, secular roots, and selected equal-pair parities checked numerically by the C99 and 50-digit `mpmath` suites.

# Code and data {#sec.code}

The code and data are archived at https://github.com/mik-tf/kronig-penney-finite-cluster-signed-inertia-gaps (DOI: 10.5281/zenodo.25837421).

The verification suite resides in `code/`, `lean/`, `figures/`, `intro/`, and `results/`:

- `lean/KPClusterInertia/` and `lean/Challenge.lean`: standalone Lean 4.36.0 library (`0 sorry`) and statement-audit template (`lake build`, `lake env lean AxiomsCheck.lean`, and per-module `leanchecker`).
- `code/certify_kp_inertia.c` and `code/run_c99.sh`: zero-libm `Q96.96` fixed-point interval certifier with `-O0 == -O2 == UBSan` parity and `--selftest` paired control and sabotage checks.
- `code/verify.py`, `code/run_all.py`, and `code/make_figures.py`: SymPy symbolic checks, 50-digit `mpmath` root counting and parity-swap verification, and figure generation.

To run the primary verification suite and prove the `KPClusterInertia` library (separately, `lean-challenge-check` compares the seven placeholder signatures in `lean/Challenge.lean` against `KPClusterInertia`):
```bash
python3 -B code/run_all.py
(cd lean && lake build && lake env lean AxiomsCheck.lean && \
  for m in Defs KernelInverse PathLimit ClusterInertia; do
    lake env leanchecker KPClusterInertia.$m || exit 1
  done)
```

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Sergio Albeverio, Friedrich Gesztesy, Raphael Høegh-Krohn, and Helge Holden, whose finite-impurity Kronig-Penney framework in *Solvable Models in Quantum Mechanics*, Second Edition, Chapter III.2.6 [AGHH05], together with M. L. Glasser's exact Green's function formulation for multiple impurities [Gla19], led us to the general finite-cluster negative-inertia classification and high-gap dichotomy.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google), ChatGPT (OpenAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, Lean 4 formalization, checks, figures, literature search and drafting.

# References {#sec.refs .unnumbered}

**[AGHH05]** S. Albeverio, F. Gesztesy, R. Høegh-Krohn, and H. Holden, *Solvable Models in Quantum Mechanics*, 2nd ed. (with an appendix by P. Exner), AMS Chelsea Publishing, Providence, RI, 2005, ISBN 978-0-8218-3624-8, doi:10.1090/chel/350.

**[Gla19]** M. L. Glasser, *A Note on the Exact Green Function for a Quantum System Decorated by Two or More Impurities*, Front. Phys. **7** (2019), 7, doi:10.3389/fphy.2019.00007.

**[GO10]** N. Goloschapova and L. Oridoroga, *On the negative spectrum of one-dimensional Schrödinger operators with point interactions*, Integral Equations Operator Theory **67** (2010), 1-14, doi:10.1007/s00020-010-1759-x, arXiv:0903.1180.

**[GS93]** F. Gesztesy and B. Simon, *A short proof of Zheludev's theorem*, Trans. Amer. Math. Soc. **335** (1993), 329-340, doi:10.1090/S0002-9947-1993-1096260-8.

**[Kas72]** Z. A. Kasamanyan, *On the Theory of Impurity Levels*, Sov. Phys. JETP **34** (1972), 648-650.

**[Kuc16]** P. Kuchment, *An overview of periodic elliptic operators*, Bull. Amer. Math. Soc. **53** (2016), 343-414, doi:10.1090/bull/1528, arXiv:1510.00971.

**[RP95]** G. B. Rybicki and W. H. Press, *Class of fast methods for processing irregularly sampled or otherwise inhomogeneous one-dimensional data*, Phys. Rev. Lett. **74** (1995), 1060-1063, doi:10.1103/PhysRevLett.74.1060, arXiv:comp-gas/9405004.
