# Gap-Free Largest and Rightmost Eigenvalue Algorithms via Matrix-Vector Queries (`FORM-21771`)

[![Verify Lean 4](https://github.com/sntntHb/gapfree-eigenvalue-matvec-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/gapfree-eigenvalue-matvec-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24776973.svg)](https://doi.org/10.5281/zenodo.24776973)
[![Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24776972.svg)](https://doi.org/10.5281/zenodo.24776972)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4141](https://img.shields.io/badge/unsolved--science-PR%20%234141-purple.svg)](https://github.com/Okidoki9903/unsolved-science/pull/4141)

This repository resolves **Problem 3.9 (`problem:gapfreelambda`)** and the companion **rightmost-eigenvalue variant** in Section 3.5 (*Largest / rightmost eigenvalue*) of *Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop* ([arXiv:2602.05394](https://arxiv.org/abs/2602.05394), February 2026):

> **Problem 3.9 (`problem:gapfreelambda`):** Consider a general nonnormal matrix $A = V \Lambda V^{-1} \in \mathbb{C}^{n \times n}$ with largest eigenvalue magnitude $|\lambda_1|$ and finite eigenvector condition number $\kappa_V = \|V\| \|V^{-1}\|$. Is there an algorithm that uses $\mathrm{poly}(\log(n \kappa_V), 1/\varepsilon)$ matrix-vector products with $A$ and returns $\lambda \in \mathbb{C}$ so that $|\lambda - \lambda'| \le \varepsilon |\lambda_1|$, where $\lambda'$ is any eigenvalue of $A$ with $|\lambda'| \ge (1 - \varepsilon)|\lambda_1|$?

---

## Summary of Main Results

| Target | Result | Matrix-Vector Query Bound & Mechanism |
|---|---|---|
| **Largest-magnitude eigenvalue** (Theorem 1, `gapfree_largest_eigenvalue`) | **AFFIRMATIVE** | Randomized algorithm using $O(\varepsilon^{-2} \log(n\kappa_V / (\varepsilon\delta)))$ matvecs (Krylov polynomial reuse across an $(\varepsilon/8)$-net of unit-circle shifts; or $O(\varepsilon^{-3} \log(n\kappa_V/(\varepsilon\delta)))$ direct shifted iterations) guarantees $|\lambda'| \ge (1-\varepsilon)|\lambda_1|$ and $|\lambda - \lambda'| \le \varepsilon|\lambda_1|$ with probability $\ge 1 - \delta$. |
| **Rightmost eigenvalue** (Theorem 2, `rightmost_real_part_bound`, `rightmost_quadratic_separation`) | **AFFIRMATIVE** | Companion randomized algorithm using $O(\varepsilon^{-4} \log(n\kappa_V / (\varepsilon\delta)))$ matvecs via right-half-plane shift $B + MI$ ($M = 10/\varepsilon$), spectral damping, and vertical quadratic shift $L I + (B - (\hat{x} + is)I)^2$ ($L = 16$) guarantees $\mathrm{Re}(\lambda') \ge x_{\max} - \varepsilon R$ and $|\lambda - \lambda'| \le \varepsilon R$. |
| **Necessity of randomization** (Proposition 3) | **LOWER BOUND** | Any deterministic matvec algorithm requires at least $n$ queries even for rank-1 Hermitian matrices ($\kappa_V = 1$) and $\varepsilon = 1/3$. |

---

## Key Proof Ideas

1. **Gap-free nonnormal spectral sandwich (`power_iter_upper`, `power_iter_lower`, `row_norm_lower`):** For any polynomial $p(z)$ and diagonalizable $A = V\Lambda V^{-1}$, pairing row $j^\star$ of $V^{-1}$ with column $j^\star$ of $V$ gives $\|w_{j^\star}\| \ge 1/\|V\|$, so taking the max of $\|p(A)^d u^{(t)}\|^{1/d}$ over $T = \lceil \log_{3/2}(1/\beta)\rceil$ random unit vectors and degree $d = \lceil \ln(2\sqrt{n}\kappa_V)/\eta \rceil$ sandwiches $\max_j |p(\lambda_j)|$ up to $(1 \pm \eta)$.
2. **Parallelogram-law recovery (`step1_radius_bounds`, `gapfree_largest_eigenvalue`):** Normalizing $B = A/r$ with $r_{\mathrm{true}} \le r \le (1 + 3\eta) r_{\mathrm{true}}$ ($\eta = \varepsilon^2/64$) places all eigenvalues inside the unit disk. Scanning an $(\varepsilon/8)$-net $c_m$ on the unit circle via $(B + c_m I)^{d_2}$ and applying the parallelogram identity $2|\mu'|^2 + 2|c_m|^2 - |\mu' + c_m|^2 = |\mu' - c_m|^2$ forces $|\mu' - c_{\hat{m}}| \le 0.7\varepsilon$ and $|\lambda - \lambda'| < \varepsilon |\lambda_1|$.
3. **Vertical quadratic shift for rightmost eigenvalues (`rightmost_real_part_bound`, `rightmost_quadratic_separation`):** Estimating $x_{\max}$ via $B + (10/\varepsilon)I$ to within $\pm\varepsilon/5$, filtering out $\mathrm{Re}(\mu_j) < x_{\max} - 0.2\varepsilon$ with $(B + MI)^K$ (leaving surviving weights within $|x' - \hat{x}| \le 0.4\varepsilon$), and scanning $16I + (B - (\hat{x} + is)I)^2$ isolates an approximate rightmost eigenvalue within $\varepsilon R$.

---

## Repository Contents

* [GapFreeEigenvalue.lean](GapFreeEigenvalue.lean) — Pure Lean 4 (`v4.36.0`) core formalization (2,828 lines, zero external imports, standard axioms `[propext, Classical.choice, Quot.sound]` only).
* [verify_all.py](verify_all.py) — Independent pure-stdlib Python verifier testing exact `Fraction` identities, exact nonnormal matrix powers, and end-to-end `algo_gapfree_largest` and `algo_rightmost` runs (exit code `0`).
* [paper/gapfree_eigenvalue.tex](paper/gapfree_eigenvalue.tex) — Standalone LaTeX manuscript with complete proofs.
* `lean-toolchain`, `CITATION.cff`, `.zenodo.json`, `LICENSE` — Reproducibility and archival metadata.

## Reproducibility

```bash
lean GapFreeEigenvalue.lean
python verify_all.py
```
